> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# mo-516669-lean

Standalone zero-import Lean `4.37.1` proof of the complete lower bound `a(n) >= n` for ALL `n >= 3` on [MathOverflow 516669](https://mathoverflow.net/questions/516669) ([google-deepmind/formal-conjectures#12854](https://github.com/google-deepmind/formal-conjectures/pull/12854)): maximum size `a(n)` of an erasure-minimal family of functions `Fin n -> Fin n`.

## Explicit family `F(n)` (exact size `n`)

For every `n >= 3`, define:

- `f0 x = if x.val = 1 then 0 else x` (merges `1` into `0`, fixes all other elements).
- `swap0 k` (`1 <= k < n`): the transposition swapping `0` and `k`.
- `F(n) = [f0, swap0 1, swap0 2, ..., swap0 (n - 1)]`.

## Proved theorems (`ALL n >= 3`, zero gaps)

1. **`nodup_family` & `length_family`:** All `n` functions in `F(n)` are pairwise distinct (`|F(n)| = n`).
2. **`family_can_erase`:** `F(n)` erases `Fin n` to `0` (`f0` kills `1`, then `f0 o swap0 k o swap0 1 o swap0 k` maps `{0, k} -> 0` and fixes all `y > k`).
3. **`without_f0_cannot_erase`:** Removing `f0` leaves only bijections (`g 0 != g 1`).
4. **`without_swap1_cannot_erase`:** Removing `swap0 1` leaves functions preserving and injective on `U = {x | x.val != 1}` (`g 0 != g 2` for `n >= 3`).
5. **`without_swapk_cannot_erase`:** Removing `swap0 k` (`k >= 2`) leaves functions fixing `k` and preserving `{x | x != k}` (`g k = k != g 0`).
6. **`mo516669_lower_bound`:** `exists F : List (Fin n -> Fin n), IsErasureMinimal F /\ F.length = n`.

## Honest scope

- **Proved:** Complete lower bound `a(n) >= n` for ALL `n >= 3`.
- **Open:** Matching upper bound `a(n) <= n` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO516669.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms` on all `7/7` exported theorems: strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
