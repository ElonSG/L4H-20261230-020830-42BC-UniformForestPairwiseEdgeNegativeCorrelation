# Forest correlation for two overlapping hubs

The four-terminal graph and factorization are specified in [the proof note](TwoHubOverlap.md).
The original additions are released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The replay checks Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. It verifies the source
manifest and uses a fresh directory for the strict Lean build, independent
kernel check and exact graph replay.

```sh
sh replay.sh "$pinned_lake_environment" "$fresh_work_directory"
```
