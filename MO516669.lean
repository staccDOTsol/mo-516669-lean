/-
MathOverflow 516669 (formal-conjectures#12854):
Erasure-Minimal Families of Functions: Complete Proof of a(n) >= n for ALL n >= 3.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

A finite family `F : List (Fin n -> Fin n)` can *erase* `Fin n` if some nonempty
composition of members of `F` (repetitions allowed) is constant. It is
*erasure-minimal* if it can erase `Fin n` and removing any single member `f ∈ F`
destroys this property.

Main theorem (`mo516669_lower_bound`):
For ALL `n : Nat` with `3 <= n`, there exists a duplicate-free erasure-minimal
family `F : List (Fin n -> Fin n)` of exact cardinality **`F.length = n`**.

Explicit family `F(n) = {f0, swap0 1, swap0 2, ..., swap0 (n - 1)}`:
- `f0 x = if x.val = 1 then 0 else x` (merges `1` into `0`, fixes all other elements).
- `swap0 k` (`1 <= k < n`): the transposition swapping `0` and `k`.

Why it is erasure-minimal (10-line book proof):
1. **Exact size `n`:** `f0` is non-injective (`f0 0 = f0 1`), while each `swap0 k`
   is an involution; and `swap0 j 0 = j ≠ k = swap0 k 0` for `j ≠ k`.
2. **Can erase:** `f0` kills `1`; then for each `k = 2, ..., n - 1`, the 4-fold
   composition `step k := f0 ∘ swap0 k ∘ swap0 1 ∘ swap0 k` maps `{0, k} -> 0`
   and fixes every `y > k`. Inductively we obtain a composition sending ALL of
   `Fin n` to `0`.
3. **Removing `f0` cannot erase:** every `swap0 k` is a bijection, so every
   composition is injective (`g 0 ≠ g 1`).
4. **Removing `swap0 1` cannot erase:** every remaining function preserves
   `U = {x | x.val ≠ 1}` and is injective on `U`, so every composition satisfies
   `g 0 ≠ g 2` (using `n >= 3`).
5. **Removing `swap0 k` (`k >= 2`) cannot erase:** every remaining function fixes
   `k` and maps `{x | x ≠ k}` into `{x | x ≠ k}`, so every composition satisfies
   `g k = k ≠ g 0`.

Honest scope: proves the complete lower bound `a(n) >= n` for ALL `n >= 3`.
The matching upper bound `a(n) <= n` remains open.
-/

namespace MO516669

/-- Composition of a list of functions on `Fin n` (head applied last). -/
def composeList {n : Nat} : List (Fin n → Fin n) → (Fin n → Fin n)
  | [] => id
  | f :: fs => fun x => f (composeList fs x)

/-- Every function in `L` belongs to `S`. -/
def AllIn {n : Nat} (S : (Fin n → Fin n) → Prop) (L : List (Fin n → Fin n)) : Prop :=
  ∀ f ∈ L, S f

/-- A predicate family `S` can erase `Fin n` if some nonempty composition of its
members is constant. -/
def CanErase {n : Nat} (S : (Fin n → Fin n) → Prop) : Prop :=
  ∃ L : List (Fin n → Fin n), L ≠ [] ∧ AllIn S L ∧
    ∃ c : Fin n, ∀ x : Fin n, composeList L x = c

/-- Erasure-minimality of a list family `F` (duplicate-free, deleting any member
breaks `CanErase`). -/
def IsErasureMinimal {n : Nat} (F : List (Fin n → Fin n)) : Prop :=
  F.Nodup ∧
  CanErase (fun f => f ∈ F) ∧
  ∀ g ∈ F, ¬ CanErase (fun f => f ∈ F ∧ f ≠ g)

/-- The merging map `f0`: sends `1` to `0` and fixes every other element. -/
def f0 (n : Nat) (hn : 3 ≤ n) (x : Fin n) : Fin n :=
  if x.val = 1 then ⟨0, by omega⟩ else x

/-- The transposition `swap0 k`: swaps `0` and `k`, fixing all other elements. -/
def swap0 (n : Nat) (k : Fin n) (x : Fin n) : Fin n :=
  if x.val = 0 then k
  else if x = k then ⟨0, by have := k.isLt; omega⟩
  else x

/-- `swap0 k` is an involution (hence bijective and injective). -/
theorem swap0_invol (n : Nat) (k x : Fin n) :
    swap0 n k (swap0 n k x) = x := by
  by_cases h0 : x.val = 0
  · have hx0 : x = ⟨0, by have := k.isLt; omega⟩ := Fin.ext h0
    simp only [swap0, h0, ite_true]
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, by have := k.isLt; omega⟩ := Fin.ext hk0
      simp [hx0, this]
    · simp [hk0, hx0]
  · by_cases hxk : x = k
    · subst hxk
      simp only [swap0, h0, ite_false, ite_true]
    · simp only [swap0, h0, hxk, ite_false]

theorem swap0_inj (n : Nat) (k : Fin n) :
    ∀ x y : Fin n, swap0 n k x = swap0 n k y → x = y := by
  intro x y h
  have := congrArg (swap0 n k) h
  rwa [swap0_invol, swap0_invol] at this

/-- `swap0 k` maps `0` to `k`. -/
theorem swap0_zero (n : Nat) (hn : 3 ≤ n) (k : Fin n) :
    swap0 n k ⟨0, by omega⟩ = k := by
  simp [swap0]

/-- `f0` is NOT injective (`f0 0 = f0 1`). -/
theorem f0_not_eq_swap0 (n : Nat) (hn : 3 ≤ n) (k : Fin n) :
    f0 n hn ≠ swap0 n k := by
  intro heq
  have h01 : f0 n hn ⟨0, by omega⟩ = f0 n hn ⟨1, by omega⟩ := by simp [f0]
  rw [heq] at h01
  have hinj := swap0_inj n k ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  have := congrArg Fin.val hinj
  simp at this

/-- Distinct `j, k` give distinct transpositions `swap0 j ≠ swap0 k`. -/
theorem swap0_eq_iff (n : Nat) (hn : 3 ≤ n) (j k : Fin n) :
    swap0 n j = swap0 n k ↔ j = k := by
  constructor
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simpa [swap0_zero n hn] using this
  · intro h; subst h; rfl

/-- The explicit family `F(n) = [f0, swap0 1, swap0 2, ..., swap0 (n - 1)]`. -/
def family (n : Nat) (hn : 3 ≤ n) : List (Fin n → Fin n) :=
  f0 n hn :: ((List.range (n - 1)).attach.map (fun ⟨i, hi⟩ =>
    swap0 n ⟨i + 1, by have := List.mem_range.mp hi; omega⟩))

/-- Exact cardinality: `|(family n hn)| = n`. -/
theorem length_family (n : Nat) (hn : 3 ≤ n) :
    (family n hn).length = n := by
  simp [family]; omega

/-- Helper: membership characterization of `family n hn`. -/
theorem mem_family_iff (n : Nat) (hn : 3 ≤ n) (g : Fin n → Fin n) :
    g ∈ family n hn ↔ g = f0 n hn ∨ ∃ k : Fin n, 1 ≤ k.val ∧ g = swap0 n k := by
  simp only [family, List.mem_cons, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
    · left; rfl
    · right; exact ⟨⟨i + 1, by have := List.mem_range.mp hi; omega⟩, by simp, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · left; rfl
    · right
      have hi : k.val - 1 ∈ List.range (n - 1) := by
        rw [List.mem_range]; have := k.isLt; omega
      refine ⟨⟨k.val - 1, hi⟩, ?_⟩
      congr 1; apply Fin.ext; simp; omega

/-- Helper: injective map preserves `Nodup`. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨x, hx, hfx⟩
    exact hnd.1 (hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx ▸ hx)

/-- Helper: `List.range m` is duplicate-free. -/
private theorem nodup_range_aux (m : Nat) : (List.range m).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_range] at hx
    simp only [List.mem_singleton] at hy
    omega

/-- `family n hn` is duplicate-free (all `n` functions are pairwise distinct). -/
theorem nodup_family (n : Nat) (hn : 3 ≤ n) : (family n hn).Nodup := by
  simp only [family, List.nodup_cons, List.mem_map, List.mem_attach, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, hi⟩, heq⟩
    exact f0_not_eq_swap0 n hn ⟨i + 1, by have := List.mem_range.mp hi; omega⟩ heq.symm
  · have hnd_att : (List.range (n - 1)).attach.Nodup := by
      have hmap : ((List.range (n - 1)).attach.map Subtype.val) = List.range (n - 1) := by
        simp
      have hnr : (List.range (n - 1)).Nodup := nodup_range_aux (n - 1)
      rw [← hmap] at hnr
      have hpw : ∀ (L : List {x // x ∈ List.range (n - 1)}),
          (L.map Subtype.val).Nodup → L.Nodup := by
        intro L hL; induction L with
        | nil => simp
        | cons a xs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hL
          simp only [List.nodup_cons]
          exact ⟨fun ha => hL.1 ⟨a, ha, rfl⟩, ih hL.2⟩
      exact hpw _ hnr
    exact nodup_map_of_inj hnd_att (fun x _ y _ hxy => by
      have := (swap0_eq_iff n hn _ _).mp hxy
      exact Subtype.ext (by have := congrArg Fin.val this; simp at this; omega))

/-- **Part 1 (`family` can erase `Fin n`):**
For every `m` with `1 <= m < n`, there exists a nonempty composition `L` of
members of `family n hn` mapping every `x : Fin n` to `0` or some `y` with `m < y.val`. -/
theorem family_can_erase (n : Nat) (hn : 3 ≤ n) :
    CanErase (fun f => f ∈ family n hn) := by
  let s1 := swap0 n ⟨1, by omega⟩
  have hf0_in : f0 n hn ∈ family n hn := (mem_family_iff n hn _).mpr (Or.inl rfl)
  have hs1_in : s1 ∈ family n hn := (mem_family_iff n hn _).mpr (Or.inr ⟨⟨1, by omega⟩, by simp, rfl⟩)
  have hstep : ∀ (m : Nat), 1 ≤ m → m < n →
      ∃ L : List (Fin n → Fin n), L ≠ [] ∧ AllIn (fun f => f ∈ family n hn) L ∧
        ∀ x : Fin n, (composeList L x).val = 0 ∨ m < (composeList L x).val := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨[f0 n hn], by simp, ?_, ?_⟩
        · intro f hf; simp at hf; subst hf; exact hf0_in
        · intro x
          simp only [composeList, id, f0]
          by_cases hx1 : x.val = 1
          · left; simp [hx1]
          · by_cases hx0 : x.val = 0
            · left; simp [hx0]
            · right; simp [hx1]; omega
      · obtain ⟨L, hne, hall, hprop⟩ := ih (by omega) (by omega)
        let k : Fin n := ⟨m + 1, hmn⟩
        let sk := swap0 n k
        have hsk_in : sk ∈ family n hn :=
          (mem_family_iff n hn _).mpr (Or.inr ⟨k, by simp [k], rfl⟩)
        let L' := [f0 n hn, sk, s1, sk] ++ L
        refine ⟨L', by simp [L'], ?_, ?_⟩
        · intro f hf
          simp only [L', List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl) | hL
          · exact hf0_in
          · exact hsk_in
          · exact hs1_in
          · exact hsk_in
          · exact hall f hL
        · intro x
          change (f0 n hn (sk (s1 (sk (composeList L x))))).val = 0 ∨
                 m + 1 < (f0 n hn (sk (s1 (sk (composeList L x))))).val
          have hy := hprop x
          generalize composeList L x = y at hy ⊢
          by_cases hy0 : y.val = 0
          · left
            have h1 : (sk y).val = m + 1 := by simp [sk, swap0, hy0, k]
            have h2 : s1 (sk y) = sk y := by
              simp only [s1, swap0]
              have hne0 : (sk y).val ≠ 0 := by omega
              have hne1 : sk y ≠ ⟨1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              simp [hne0, hne1]
            rw [h2]
            have h3 : sk (sk y) = y := swap0_invol n k y
            rw [h3]
            simp [f0, hy0]
          · have hym : m + 1 ≤ y.val := by omega
            by_cases hyk : y.val = m + 1
            · left
              have hyeq : y = k := Fin.ext hyk
              rw [hyeq]
              have h1 : sk k = ⟨0, by omega⟩ := by simp [sk, swap0, k]
              have h2 : s1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by simp [s1, swap0]
              have h3 : sk ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
                simp only [sk, swap0]
                have hne1k : (⟨1, by omega⟩ : Fin n) ≠ k := by
                  intro h; have := congrArg Fin.val h; simp [k] at this; omega
                simp [hne1k]
              rw [h1, h2, h3]
              simp [f0]
            · right
              have hygt : m + 1 < y.val := by omega
              have hne0 : y.val ≠ 0 := by omega
              have hnek : y ≠ k := by
                intro h; have := congrArg Fin.val h; simp [k] at this; omega
              have hne1 : y ≠ ⟨1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              have h1 : sk y = y := by simp [sk, swap0, hne0, hnek]
              have h2 : s1 y = y := by simp [s1, swap0, hne0, hne1]
              have h3 : f0 n hn y = y := by simp [f0]; omega
              rw [h1, h2, h1, h3]; exact hygt
  obtain ⟨L, hne, hall, hprop⟩ := hstep (n - 1) (by omega) (by omega)
  refine ⟨L, hne, hall, ⟨0, by omega⟩, fun x => ?_⟩
  apply Fin.ext
  have := hprop x
  have hlt := (composeList L x).isLt
  simp; omega

/-- **Part 2: removing `f0` cannot erase `Fin n`.** -/
theorem without_f0_cannot_erase (n : Nat) (hn : 3 ≤ n) :
    ¬ CanErase (fun f => f ∈ family n hn ∧ f ≠ f0 n hn) := by
  rintro ⟨L, _, hall, c, hc⟩
  have hinj : ∀ (M : List (Fin n → Fin n)),
      AllIn (fun f => f ∈ family n hn ∧ f ≠ f0 n hn) M →
      ∀ x y : Fin n, composeList M x = composeList M y → x = y := by
    intro M hM; induction M with
    | nil => intro x y h; exact h
    | cons f fs ih =>
      have ⟨hf_in, hf_ne⟩ := hM f (List.mem_cons_self ..)
      have hfs := fun g hg => hM g (List.mem_cons_of_mem f hg)
      intro x y h
      simp only [composeList] at h
      rcases (mem_family_iff n hn f).mp hf_in with rfl | ⟨k, _, rfl⟩
      · exact absurd rfl hf_ne
      · exact ih hfs x y (swap0_inj n k _ _ h)
  have h01 := hinj L hall ⟨0, by omega⟩ ⟨1, by omega⟩ ((hc ⟨0, by omega⟩).trans (hc ⟨1, by omega⟩).symm)
  have := congrArg Fin.val h01
  simp at this

/-- **Part 3: removing `swap0 1` cannot erase `Fin n`.** -/
theorem without_swap1_cannot_erase (n : Nat) (hn : 3 ≤ n) :
    ¬ CanErase (fun f => f ∈ family n hn ∧ f ≠ swap0 n ⟨1, by omega⟩) := by
  rintro ⟨L, _, hall, c, hc⟩
  let U : Fin n → Prop := fun x => x.val ≠ 1
  have hpres_inj : ∀ (M : List (Fin n → Fin n)),
      AllIn (fun f => f ∈ family n hn ∧ f ≠ swap0 n ⟨1, by omega⟩) M →
      (∀ x, U x → U (composeList M x)) ∧
      (∀ x y, U x → U y → composeList M x = composeList M y → x = y) := by
    intro M hM; induction M with
    | nil => exact ⟨fun _ h => h, fun _ _ _ _ h => h⟩
    | cons f fs ih =>
      have ⟨hf_in, hf_ne⟩ := hM f (List.mem_cons_self ..)
      obtain ⟨hpres, hinj⟩ := ih (fun g hg => hM g (List.mem_cons_of_mem f hg))
      rcases (mem_family_iff n hn f).mp hf_in with rfl | ⟨k, hk1, rfl⟩
      · have hf0_id : ∀ z, U z → f0 n hn z = z := by
          intro z hz; simp only [f0]; simp [U] at hz; simp [hz]
        exact ⟨fun x hx => by simp only [composeList]; rw [hf0_id _ (hpres x hx)]; exact hpres x hx,
          fun x y hx hy heq => by
            simp only [composeList] at heq
            rw [hf0_id _ (hpres x hx), hf0_id _ (hpres y hy)] at heq
            exact hinj x y hx hy heq⟩
      · have hk_ge2 : k.val ≠ 1 := by
          intro h1; exact hf_ne (by congr 1; apply Fin.ext; exact h1)
        have hswap_U : ∀ z, U z → U (swap0 n k z) := by
          intro z hz
          simp only [U, swap0]
          by_cases hz0 : z.val = 0
          · simp [hz0]; exact hk_ge2
          · by_cases hzk : z = k
            · subst hzk; have hz0' : z.val ≠ 0 := by omega
              simp [hz0']
            · simp [hz0, hzk]; exact hz
        exact ⟨fun x hx => hswap_U _ (hpres x hx),
          fun x y hx hy heq => hinj x y hx hy (swap0_inj n k _ _ heq)⟩
  have h02 := (hpres_inj L hall).2 ⟨0, by omega⟩ ⟨2, by omega⟩
    (by simp [U]) (by simp [U]) ((hc ⟨0, by omega⟩).trans (hc ⟨2, by omega⟩).symm)
  have := congrArg Fin.val h02
  simp at this

/-- **Part 4: removing `swap0 k` (`k >= 2`) cannot erase `Fin n`.** -/
theorem without_swapk_cannot_erase (n : Nat) (hn : 3 ≤ n) (k : Fin n) (hk2 : 2 ≤ k.val) :
    ¬ CanErase (fun f => f ∈ family n hn ∧ f ≠ swap0 n k) := by
  rintro ⟨L, _, hall, c, hc⟩
  have hfix : ∀ (M : List (Fin n → Fin n)),
      AllIn (fun f => f ∈ family n hn ∧ f ≠ swap0 n k) M →
      composeList M k = k ∧ (∀ x : Fin n, x ≠ k → composeList M x ≠ k) := by
    intro M hM; induction M with
    | nil => exact ⟨rfl, fun _ h => h⟩
    | cons f fs ih =>
      have ⟨hf_in, hf_ne⟩ := hM f (List.mem_cons_self ..)
      obtain ⟨hfk, hfne⟩ := ih (fun g hg => hM g (List.mem_cons_of_mem f hg))
      rcases (mem_family_iff n hn f).mp hf_in with rfl | ⟨j, _, rfl⟩
      · have hfix_f0 : f0 n hn k = k := by simp [f0]; omega
        refine ⟨by simp only [composeList, hfk, hfix_f0], fun x hx heq => ?_⟩
        simp only [composeList] at heq
        have hne := hfne x hx
        by_cases h1 : (composeList fs x).val = 1
        · simp [f0, h1] at heq; have := congrArg Fin.val heq; simp at this; omega
        · simp [f0, h1] at heq; exact hne heq
      · have hjk : j ≠ k := fun h => hf_ne (by rw [h])
        have hfix_sj : swap0 n j k = k := by
          simp only [swap0]
          have h0 : k.val ≠ 0 := by omega
          have hne : k ≠ j := hjk.symm
          simp [h0, hne]
        refine ⟨by simp only [composeList, hfk, hfix_sj], fun x hx heq => ?_⟩
        simp only [composeList] at heq
        rw [← hfix_sj] at heq
        exact hfne x hx (swap0_inj n j _ _ heq)
  obtain ⟨hck, hne0⟩ := hfix L hall
  have h0k : (⟨0, by omega⟩ : Fin n) ≠ k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  exact hne0 ⟨0, by omega⟩ h0k ((hc ⟨0, by omega⟩).trans ((hc k).symm.trans hck))

/-- **Main theorem (`MO/516669`, complete proof of `a(n) >= n` for ALL `n >= 3`):**
For every natural number `n >= 3`, there exists a duplicate-free erasure-minimal
family `F : List (Fin n -> Fin n)` of exact size `F.length = n`. -/
theorem mo516669_lower_bound (n : Nat) (hn : 3 ≤ n) :
    ∃ F : List (Fin n → Fin n), IsErasureMinimal F ∧ F.length = n := by
  refine ⟨family n hn, ⟨nodup_family n hn, family_can_erase n hn, ?_⟩, length_family n hn⟩
  intro g hg
  rcases (mem_family_iff n hn g).mp hg with rfl | ⟨k, hk1, rfl⟩
  · exact without_f0_cannot_erase n hn
  · by_cases h1 : k.val = 1
    · have heq : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [heq]; exact without_swap1_cannot_erase n hn
    · exact without_swapk_cannot_erase n hn k (by omega)

end MO516669
