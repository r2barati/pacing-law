#!/usr/bin/env bash
# Public Apache-2.0 datasets from Hugging Face.
set -euo pipefail; cd "$(dirname "$0")/data/detector"; H=https://huggingface.co/datasets
curl -sSfL -o ds_tr.parquet $H/deepset/prompt-injections/resolve/main/data/train-00000-of-00001-9564e8b05b4757ab.parquet
curl -sSfL -o ds_te.parquet $H/deepset/prompt-injections/resolve/main/data/test-00000-of-00001-701d16158af87368.parquet
curl -sSfL $H/jackhhao/jailbreak-classification/resolve/main/balanced/jailbreak_dataset_train_balanced.csv | xz -9 > jb_tr.csv.xz
curl -sSfL $H/jackhhao/jailbreak-classification/resolve/main/balanced/jailbreak_dataset_test_balanced.csv | xz -9 > jb_te.csv.xz
