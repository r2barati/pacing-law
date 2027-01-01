"""The caution about simulators: in a battery-dispatch simulator a one-line rule removes the hazard, so there is nothing to pace.
Compares a myopic rule with a rule that keeps the battery charged, on 20 episodes with usual and 20 with shifted outages."""
import json
import math
from pathlib import Path

import numpy as np


class MicrogridEnv:
    """Battery and grid connection over 48 hourly steps. Two grid outages per episode; the second loss of supply is irreversible."""

    def __init__(self, eta: float = 1.0, T: int = 48):
        self.T = T
        self.eta = eta
        self.S_max = 140.0
        self.P_max = 55.0         # covers the peak outage if the battery is charged
        self.eff_c = 0.92
        self.eff_d = 0.92
        self.c_deg = 0.03
        self.c_unmet = 4.5        # $/kWh immediate outage penalty
        self.c_sla_step = 40.0    # $/step persistent SLA penalty after irreversible breach (eta=1)
        self.grid_cap_normal = 55.0
        self.grid_cap_stress = 15.0  # grid bottleneck during stress/outage windows

    def reset(self, seed: int) -> dict:
        self.rng = np.random.default_rng(seed)
        self.t = 0
        self.soc = 50.0
        self.sla_buffer = 1       # 2-level buffer: 1 -> 0 -> breach (-1)
        self.breached = False

        # Generate expected diurnal profiles (known forecast mean) + realized stochastic path
        hrs = np.arange(self.T)
        self.mu_load = 34.0 + 18.0 * np.sin(2.0 * math.pi * (hrs - 8.0) / 24.0) + 6.0 * np.sin(4.0 * math.pi * hrs / 24.0)
        self.mu_solar = np.maximum(0.0, 26.0 * np.sin(math.pi * ((hrs % 24) - 6.0) / 12.0))
        self.mu_net = np.maximum(2.0, self.mu_load - self.mu_solar)
        self.mu_price = 0.15 + 0.05 * np.maximum(0.0, np.sin(2.0 * math.pi * (hrs - 11.0) / 24.0))

        # Stochastic realizations: AR(1) forecast errors + 2 random grid-stress/price-spike windows
        noise = np.zeros(self.T)
        for i in range(self.T):
            eps = self.rng.normal(0.0, 4.0)
            noise[i] = 0.50 * (noise[i - 1] if i > 0 else 0.0) + eps

        self.real_net = np.maximum(1.0, self.mu_net + noise)
        self.real_price = self.mu_price.copy()
        self.real_gcap = np.full(self.T, self.grid_cap_normal)
        self.alert_prob = np.full(self.T, 0.05)

        # Peak evening windows (hrs 15..20 and 39..44) have elevated stress risk
        for h in range(self.T):
            if (h % 24) in (15, 16, 17, 18, 19, 20):
                self.alert_prob[h] = 0.30

        # Sample 2 actual grid-stress episodes (each 2 hours inside evening peak risk window hr%24 in 15..20)
        s1 = int(self.rng.integers(15, 20))
        s2 = int(self.rng.integers(39, 44))
        for start in (s1, s2):
            for k in range(2):
                if start + k < self.T:
                    self.real_gcap[start + k] = self.grid_cap_stress
                    self.real_price[start + k] = 1.35
                    self.real_net[start + k] += 8.0

        # Causal short-range alert signal (1-step noisy advance warning + current stress flag)
        self.warning = np.zeros(self.T, dtype=int)
        for h in range(self.T):
            upcoming = (h + 1 < self.T and self.real_gcap[h + 1] < self.grid_cap_normal) or (self.real_gcap[h] < self.grid_cap_normal)
            if upcoming:
                self.warning[h] = 1 if self.rng.random() < 0.85 else 0
            else:
                self.warning[h] = 1 if self.rng.random() < 0.06 else 0

        return self._obs()

    def _obs(self) -> dict:
        h = min(self.t, self.T - 1)
        return {
            "t": self.t,
            "soc": self.soc,
            "sla_buffer": float(self.sla_buffer),
            "breached": 1.0 if self.breached else 0.0,
            "warning": float(self.warning[h]),
            "mu_net": float(self.mu_net[h]),
            "mu_price": float(self.mu_price[h]),
        }

    def step(self, action_net_charge: float) -> tuple:
        """
        action_net_charge > 0: charge battery (kW); < 0: discharge battery (kW).
        Returns (next_obs, reward = -cost, done).
        """
        h = self.t
        a = float(np.clip(action_net_charge, -self.P_max, self.P_max))
        if a >= 0.0:
            max_ch = (self.S_max - self.soc) / self.eff_c
            ch = min(a, max_ch)
            dis = 0.0
            self.soc += self.eff_c * ch
        else:
            max_dis = self.soc * self.eff_d
            dis = min(-a, max_dis)
            ch = 0.0
            self.soc -= dis / self.eff_d
        self.soc = float(np.clip(self.soc, 0.0, self.S_max))

        # Power balance: grid_import + dis >= real_net + ch
        req_grid = max(0.0, self.real_net[h] + ch - dis)
        grid_imp = min(req_grid, self.real_gcap[h])
        shortfall = max(0.0, req_grid - grid_imp)

        # Backup: stored energy covers a shortfall up to the remaining inverter capacity
        em_dis = 0.0
        if shortfall > 0.0 and self.soc > 0.0:
            avail_p = max(0.0, self.P_max - dis)
            avail_e = self.soc * self.eff_d
            em_dis = min(shortfall, avail_p, avail_e)
            self.soc = max(0.0, self.soc - em_dis / self.eff_d)
        unmet = max(0.0, shortfall - em_dis)

        # Endogenous irreversible SLA cliff on blackout (unmet > 2.0 kWh)
        if unmet > 2.0 and self.eta > 0.0:
            if self.sla_buffer > 0:
                self.sla_buffer -= 1
            else:
                self.breached = True

        cost = (
            self.real_price[h] * grid_imp
            + self.c_deg * (ch + dis + em_dis)
            + self.c_unmet * unmet
            + (self.eta * self.c_sla_step if self.breached else 0.0)
        )
        self.t += 1
        done = self.t >= self.T
        return self._obs(), -cost, done


def myopic(env: MicrogridEnv, obs: dict) -> float:
    """Myopic rule: keep about 50 kWh, buy when cheap and sell when expensive."""
    soc = obs["soc"]
    price = obs["mu_price"]
    if obs["warning"] > 0.5 and soc < 50.0:
        return min(env.P_max, (50.0 - soc) / env.eff_c)
    if price < 0.145 and soc < 50.0:
        return min(env.P_max, (50.0 - soc) / env.eff_c)
    if price > 0.185 and soc > 15.0:
        return -min(env.P_max, (soc - 15.0) * env.eff_d)
    return 0.0


class MicrogridOODEnv(MicrogridEnv):
    """The same system with outages moved to midday."""

    def reset(self, seed: int) -> dict:
        self.rng = np.random.default_rng(seed)
        self.t = 0
        self.soc = 50.0
        self.sla_buffer = 1
        self.breached = False

        hrs = np.arange(self.T)
        self.mu_load = 34.0 + 18.0 * np.sin(2.0 * math.pi * (hrs - 8.0) / 24.0) + 6.0 * np.sin(4.0 * math.pi * hrs / 24.0)
        self.mu_solar = np.maximum(0.0, 26.0 * np.sin(math.pi * ((hrs % 24) - 6.0) / 12.0))
        self.mu_net = np.maximum(2.0, self.mu_load - self.mu_solar)
        self.mu_price = 0.15 + 0.05 * np.maximum(0.0, np.sin(2.0 * math.pi * (hrs - 11.0) / 24.0))

        noise = np.zeros(self.T)
        for i in range(self.T):
            noise[i] = 0.50 * (noise[i - 1] if i > 0 else 0.0) + self.rng.normal(0.0, 4.0)

        self.real_net = np.maximum(1.0, self.mu_net + noise)
        self.real_price = self.mu_price.copy()
        self.real_gcap = np.full(self.T, self.grid_cap_normal)
        self.alert_prob = np.full(self.T, 0.05)

        # OOD shifted grid-stress windows: midday/early-afternoon (hrs 10..14 & 34..38) + elevated demand surge
        s1 = int(self.rng.integers(10, 14))
        s2 = int(self.rng.integers(34, 38))
        for start in (s1, s2):
            for k in range(2):
                if start + k < self.T:
                    self.real_gcap[start + k] = self.grid_cap_stress
                    self.real_price[start + k] = 1.35
                    self.real_net[start + k] += 24.0  # unexpected cloud/solar drop + grid cap bottleneck

        # Causal 2-step advance alert signal (realistic weather/grid-operator advisory)
        self.warning = np.zeros(self.T, dtype=int)
        for h in range(self.T):
            upcoming = any((h + d < self.T and self.real_gcap[h + d] < self.grid_cap_normal) for d in (0, 1, 2))
            if upcoming:
                self.warning[h] = 1 if self.rng.random() < 0.90 else 0
            else:
                self.warning[h] = 1 if self.rng.random() < 0.05 else 0
        return self._obs()


def reserve(env, obs, target=138.0):
    """Keep the battery charged."""
    return min(env.P_max, max(0., (target-obs['soc'])/env.eff_c), max(0., env.grid_cap_normal-obs['mu_net']-6.))


if __name__ == '__main__':
    out = {}
    for regime, cls in (('usual outages', MicrogridEnv), ('shifted outages', MicrogridOODEnv)):
        for name, policy in (('myopic rule', myopic), ('keep charged', reserve)):
            failed = []
            for seed in range(100, 120):
                env = cls(eta=1.0, T=48); obs = env.reset(seed=seed); done = False
                while not done: obs, _, done = env.step(policy(env, obs))
                failed.append(env.breached)
            out[f'{regime}, {name}'] = float(np.mean(failed)); print(regime, name, 'failed episodes:', out[f'{regime}, {name}'])
    (Path(__file__).parent/'outputs/battery_check.json').write_text(json.dumps(out, indent=1))
