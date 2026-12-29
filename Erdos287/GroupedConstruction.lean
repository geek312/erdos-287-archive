import Erdos287.Scheme5GroupedConstellation

/-!
# Nearly equally spaced divisibility sets

Separate the old gaps faster than the target diameter. A factorial dilation
then kills the gcd of every pair of new gaps with different right endpoints.
The other pairs are automatically compatible. A single CRT translation
gives the divisibility condition at all pairs, including within groups.

This is an existence argument. The iterated factorials are not intended as
a small effective bound for the size of the coefficients.
-/

namespace Erdos287.Scheme5

open Finset

private theorem primePower_modEq {a b n : ℕ}
    (h : ∀ p k : ℕ, Nat.Prime p → 1 ≤ k → p^k ∣ n → a ≡ b [MOD p^k]) :
    a ≡ b [MOD n] := by
  rcases le_total a b with ab | ba
  · apply (Nat.modEq_iff_dvd' ab).mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k => exact (h p _ hp (by omega) hk).dvd'
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' ba).mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k => exact (h p _ hp (by omega) hk).symm.dvd'

/-- Finite CRT with compatible residues, allowing noncoprime moduli. -/
theorem compatible_crt {ι : Type*} (s : Finset ι) (a q : ι → ℕ)
    (pos : ∀ i ∈ s, 0 < q i)
    (compat : ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (q i) (q j)]) :
    ∃ r : ℕ, ∀ i ∈ s, r ≡ a i [MOD q i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
      (fun j hj k hk => compat j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    let L := (s.image q).lcm id
    have agree : a i ≡ r [MOD Nat.gcd (q i) L] := by
      apply primePower_modEq
      intro p k hp hk dvd
      have di := dvd.trans (Nat.gcd_dvd_left _ _)
      have dl := dvd.trans (Nat.gcd_dvd_right _ _)
      have hpos : ∀ x ∈ s.image q, 0 < x := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact pos j (mem_insert_of_mem hj)
      obtain ⟨x,hx,dx⟩ := (Scheme3.prime_pow_dvd_finset_lcm_iff hp hk hpos).mp dl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have h := compat i (mem_insert_self _ _) j (mem_insert_of_mem hj)
      exact (h.of_dvd (Nat.dvd_gcd di dx)).trans ((hr j hj).of_dvd dx).symm
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder' agree
    refine ⟨b, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hb
    · have hq : q j ∣ L := Finset.dvd_lcm (f := id) (mem_image_of_mem q hj)
      exact (hb'.of_dvd hq).trans (hr j hj)

private def seed (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => seed B j + (B * seed B j + 1) * Nat.factorial (seed B j)

private theorem seed_step (B j : ℕ) :
    seed B j + B * seed B j < seed B (j+1) := by
  rw [seed]
  have := Nat.mul_le_mul_left (B * seed B j + 1) (Nat.factorial_pos (seed B j))
  omega

private theorem seed_mono (B : ℕ) : StrictMono (seed B) :=
  strictMono_nat_of_lt_succ (fun i => by have := seed_step B i; omega)

private theorem seed_residue {B i j r : ℕ} (ij : i < j) (jr : j ≤ r) :
    seed B r ≡ seed B i [MOD seed B j - seed B i] := by
  induction r, jr using Nat.le_induction with
  | base => exact Nat.modEq_sub ((seed_mono B ij).le)
  | succ r h ih =>
    have div := Nat.dvd_factorial (Nat.sub_pos_of_lt (seed_mono B ij))
      ((Nat.sub_le _ _).trans ((seed_mono B).monotone h))
    rw [seed]
    simpa using ih.add ((dvd_mul_of_dvd_right div (B * seed B r + 1)).modEq_zero_nat)

private def dilation (B : ℕ) := Nat.factorial (B * seed B B + seed B B + 1)

private def offset (B i : ℕ) := seed B i + dilation B * i

private theorem offset_mono (B : ℕ) : StrictMono (offset B) := by
  intro i j hij
  have := seed_mono B hij
  have := Nat.mul_le_mul_left (dilation B) hij.le
  unfold offset
  omega

private theorem offset_diff {B i j : ℕ} (ij : i < j) :
    offset B j - offset B i = seed B j - seed B i + dilation B * (j - i) := by
  have := seed_mono B ij
  have := Nat.mul_le_mul_left (dilation B) ij.le
  rw [Nat.mul_sub]
  unfold offset
  omega

/-- The determinant is nonzero because the gap ending at l dominates every
earlier gap even after multiplication by the target diameter. -/
private theorem gcd_dvd_dilation {B i j k l : ℕ}
    (ij : i < j) (kl : k < l) (jl : j < l) (lb : l ≤ B) :
    Nat.gcd (offset B j - offset B i) (offset B l - offset B k) ∣ dilation B := by
  let a := seed B j - seed B i
  let b := seed B l - seed B k
  let g := Nat.gcd (offset B j - offset B i) (offset B l - offset B k)
  have ja : j ≤ l-1 := by omega
  have ka : k ≤ l-1 := by omega
  have aj : a ≤ seed B (l-1) :=
    (Nat.sub_le _ _).trans ((seed_mono B).monotone ja)
  have ak := (seed_mono B).monotone ka
  have step := seed_step B (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at step
  have ab : (l-k)*a < (j-i)*b := by
    have small := Nat.mul_le_mul (by omega : l-k ≤ B) aj
    have big : b ≤ (j-i)*b := by
      simpa using Nat.mul_le_mul_right b (by omega : 1 ≤ j-i)
    dsimp only [b] at big ⊢
    omega
  have bd : (j-i)*b ≤ B * seed B B :=
    Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans ((seed_mono B).monotone lb))
  have left : g ∣ (j-i)*(b + dilation B*(l-k)) := by
    apply dvd_mul_of_dvd_right
    rw [show b + dilation B*(l-k) = offset B l - offset B k from (offset_diff kl).symm]
    exact Nat.gcd_dvd_right _ _
  have right : g ∣ (l-k)*(a + dilation B*(j-i)) := by
    apply dvd_mul_of_dvd_right
    rw [show a + dilation B*(j-i) = offset B j - offset B i from (offset_diff ij).symm]
    exact Nat.gcd_dvd_left _ _
  have determinant := Nat.dvd_sub left right
  rw [Nat.mul_add, Nat.mul_add (l-k),
    show (j-i)*(dilation B*(l-k)) = (l-k)*(dilation B*(j-i)) by ring,
    Nat.add_sub_add_right] at determinant
  exact dvd_trans determinant
    (Nat.dvd_factorial (Nat.sub_pos_of_lt ab) (by omega : (j-i)*b - (l-k)*a ≤
      B * seed B B + seed B B + 1))

private theorem common_residue {B i j g : ℕ} (ij : i < j) (jb : j ≤ B)
    (h : g ∣ offset B j - offset B i) (hg : g ∣ dilation B) :
    offset B i ≡ seed B B [MOD g] := by
  rw [offset_diff ij] at h
  have h' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hg (j-i))).mpr h
  have hi := ((seed_residue (B := B) ij jb).symm.of_dvd h')
  simpa [offset] using hi.add ((dvd_mul_of_dvd_left hg i).modEq_zero_nat)

private theorem offset_compat {B i j k l : ℕ}
    (ij : i < j) (jb : j ≤ B) (kl : k < l) (lb : l ≤ B) :
    offset B i ≡ offset B k [MOD Nat.gcd (offset B j - offset B i)
      (offset B l - offset B k)] := by
  by_cases h : j = l
  · subst l
    exact ((Nat.modEq_sub (offset_mono B ij).le).symm.of_dvd
      (Nat.gcd_dvd_left _ _)).trans
      ((Nat.modEq_sub (offset_mono B kl).le).of_dvd (Nat.gcd_dvd_right _ _))
  have hd : Nat.gcd (offset B j - offset B i) (offset B l - offset B k) ∣ dilation B := by
    rcases lt_or_gt_of_ne h with h | h
    · exact gcd_dvd_dilation ij kl h lb
    · rw [Nat.gcd_comm]
      exact gcd_dvd_dilation kl ij h jb
  exact (common_residue ij jb (Nat.gcd_dvd_left _ _) hd).trans
    (common_residue kl lb (Nat.gcd_dvd_right _ _) hd).symm

/-- An arbitrarily long near-progression with all differences dividing both
endpoints. The error in each difference is strictly less than one step. -/
theorem exists_divisible_progression (B : ℕ) :
    ∃ (x : ℕ → ℕ) (T : ℕ), 0 < T ∧ StrictMono x ∧ 0 < x 0 ∧
      ∀ i j : ℕ, i < j → j ≤ B →
        (x j - x i) ∣ x i ∧
        T * (j-i) ≤ x j - x i ∧ x j - x i < T * (j-i+1) := by
  let pairs := ((range (B+1)) ×ˢ (range (B+1))).filter
    (fun e : ℕ × ℕ => e.1 < e.2)
  let a (e : ℕ × ℕ) := offset B e.1
  let q (e : ℕ × ℕ) := offset B e.2 - offset B e.1
  have valid (e : ℕ × ℕ) (h : e ∈ pairs) : e.1 < e.2 ∧ e.2 ≤ B := by
    simp [pairs] at h
    omega
  have qp (e : ℕ × ℕ) (h : e ∈ pairs) : 0 < q e :=
    Nat.sub_pos_of_lt (offset_mono B (valid e h).1)
  obtain ⟨r,hr⟩ := compatible_crt pairs a q qp
    (fun i hi j hj => offset_compat (valid i hi).1 (valid i hi).2
      (valid j hj).1 (valid j hj).2)
  let R := (r+1) * Nat.factorial (offset B B)
  let c := R-r
  have cp : 0 < c := by
    have := Nat.mul_le_mul_left (r+1) (Nat.factorial_pos (offset B B))
    dsimp [c, R]
    omega
  let x (i : ℕ) := offset B i + c
  refine ⟨x, dilation B, Nat.factorial_pos _, fun i j hij =>
    Nat.add_lt_add_right (offset_mono B hij) c, by dsimp [x]; omega, ?_⟩
  intro i j ij jb
  have eq : x j - x i = offset B j - offset B i := Nat.add_sub_add_right _ _ _
  rw [eq]
  constructor
  · have mem : (i,j) ∈ pairs := by simp [pairs]; omega
    have mod : r ≡ offset B i [MOD offset B j - offset B i] := hr (i,j) mem
    have div : offset B j - offset B i ∣ R :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial (qp (i,j) mem)
        ((Nat.sub_le _ _).trans ((offset_mono B).monotone jb))) _
    apply Nat.modEq_zero_iff_dvd.mp
    exact (mod.symm.add_right c).trans
      (by rw [show r + c = R by dsimp [c] at cp ⊢; omega]; exact div.modEq_zero_nat)
  · have hb := (seed_mono B).monotone jb
    have hd : seed B B < dilation B := by
      unfold dilation
      exact lt_of_lt_of_le (by omega) (Nat.self_le_factorial _)
    rw [offset_diff ij, Nat.mul_add, Nat.mul_one]
    omega

private def ix {G m : ℕ} (g : Fin G) (i : Fin m) := 10001 * (m * g.val) + i.val

private theorem ix_le {G m : ℕ} (g : Fin G) (i : Fin m) :
    ix g i ≤ 10001 * (m * G) := by
  have h := Nat.mul_le_mul_left m (show g.val + 1 ≤ G from g.isLt)
  rw [Nat.mul_succ] at h
  unfold ix
  omega

private theorem ix_lt {G m : ℕ} {g h : Fin G} (gh : g.val < h.val) (i j : Fin m) :
    ix g i < ix h j := by
  have h := Nat.mul_le_mul_left m (show g.val + 1 ≤ h.val from gh)
  rw [Nat.mul_succ] at h
  unfold ix
  omega

private theorem ix_spacing {G m : ℕ} {g h : Fin G} (gh : g.val < h.val) (i j : Fin m)
    {T q : ℕ} (h₁ : T * (ix h j - ix g i) ≤ q) (h₂ : q < T * (ix h j - ix g i + 1)) :
    9999 * ((h.val - g.val) * (10001 * (T * m))) ≤ 10000 * q ∧
    10000 * q ≤ 10001 * ((h.val - g.val) * (10001 * (T * m))) := by
  have iT := Nat.mul_le_mul_left T (show i.val + 1 ≤ m from i.isLt)
  have jT := Nat.mul_le_mul_left T (show j.val + 1 ≤ m from j.isLt)
  rw [Nat.mul_succ] at iT jT h₂
  have big : T*m ≤ T*(m*(h.val-g.val)) := by
    apply Nat.mul_le_mul_left T
    simpa using Nat.mul_le_mul_left m (show 1 ≤ h.val-g.val by omega)
  have ij := ix_lt gh i j
  have e : ix h j - ix g i + i.val = 10001 * (m * (h.val - g.val)) + j.val := by
    have hmul := Nat.mul_le_mul_left m gh.le
    rw [Nat.mul_sub]
    unfold ix at *
    omega
  have scaled := congrArg (T * ·) e
  rw [Nat.mul_add, Nat.mul_add T, Nat.mul_left_comm T 10001] at scaled
  rw [show (h.val - g.val) * (10001 * (T * m)) =
    10001 * (T * (m * (h.val - g.val))) by ring]
  omega

/-- All sites are distinct in lexicographic order. Every positive difference
divides the lower endpoint, including the unused pairs. -/
theorem exists_grouped_constellation (G d m : ℕ) (hm : 0 < m) :
    ∃ F : GroupedConstellation G d m,
      (∀ g, StrictMono (F.site g)) ∧
      (∀ g h : Fin G, g.val < h.val → ∀ i j, F.site g i < F.site h j) ∧
      ∀ g h i j, F.site g i < F.site h j →
        (F.site h j - F.site g i) ∣ F.site g i := by
  let B := 10001 * (m*G)
  obtain ⟨x,T,hT,mono,pos,pairs⟩ := exists_divisible_progression B
  have bounds (g : Fin G) (i : Fin m) :
      0 < x (ix g i) ∧ x (ix g i) ≤ x B :=
    ⟨pos.trans_le (mono.monotone (Nat.zero_le _)), mono.monotone (ix_le g i)⟩
  let F : GroupedConstellation G d m := {
    site := fun g i => x (ix g i)
    Δ := 10001 * (T*m)
    U := Nat.factorial (x B)
    D := x B
    step_pos := Nat.mul_pos (by decide) (Nat.mul_pos hT hm)
    scale_pos := Nat.factorial_pos _
    bound_pos := pos.trans_le (mono.monotone (Nat.zero_le _))
    site_bound := bounds
    site_dvd := fun g i => dvd_mul_of_dvd_left
      (Nat.dvd_factorial (bounds g i).1 (bounds g i).2) _
    spacing := by
      intro g h gh _ i j
      obtain ⟨div,lo,hi⟩ := pairs _ _ (ix_lt gh i j) (ix_le h j)
      exact ⟨div, ix_spacing gh i j lo hi⟩
  }
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g i j ij
    exact mono (show ix g i < ix g j from Nat.add_lt_add_left ij _)
  · intro g h gh i j
    exact mono (ix_lt gh i j)
  · intro g h i j lt
    have ij : ix g i < ix h j := mono.lt_iff_lt.mp lt
    exact (pairs _ _ ij (ix_le h j)).1

end Erdos287.Scheme5
