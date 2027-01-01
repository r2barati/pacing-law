"""When to spend a limited budget of checks against an adversary who can see it."""
from .game import NO_DETECTOR, checks_needed, concave_roc, exact_game, f_of, g_of, law, roc_from_scores, silent_game, silent_law, worst_case_loss
from .pacer import Pacer

__all__ = ["NO_DETECTOR", "Pacer", "checks_needed", "concave_roc", "exact_game", "f_of", "g_of", "law", "roc_from_scores", "silent_game", "silent_law", "worst_case_loss"]
__version__ = "0.1.1"
