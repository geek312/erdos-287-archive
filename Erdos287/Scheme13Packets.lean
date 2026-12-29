import Erdos287.Scheme13PacketSplit

/-! Disjoint factorable packets of the exact signed polynomial.
The dispersion estimate will concern their joint sum. -/
namespace Erdos287.Scheme13Packets
open Finset Scheme9 Scheme13Packing Scheme10Far Chen.LinearSieve
open Scheme12WellFactorableCollapse
open Scheme12ContractedRosser (coeff coeff_retain supported_squarefree)
open scoped Classical
noncomputable section

def raw (R : RosserCut) (t : ℕ) : ℝ := rosserCoefficient R.P R.z true R.D t

variable {R : RosserCut} {t : ℕ}

theorem occurrence (h : raw R t ≠ 0) :
    ∃ ps ∈ rosserTerms R.P R.z true R.D, ps.prod = t := by
  by_contra hn
  exact h (by rw [raw,rosserCoefficient,dif_neg hn])

theorem support (h : raw R t ≠ 0) : 0 < t ∧ (t:ℝ) < R.D := by
  obtain ⟨ps,he,rfl⟩ := occurrence h
  exact ⟨Nat.pos_of_ne_zero (supported_squarefree R h).ne_zero,
    mem_rosserTerms_prod_lt R.P (fun p hp => (R.prime p hp).two_le) R.z true R.D R.level he⟩

theorem candidates (h : raw R t ≠ 0) :
    ∃ m, Anchor R.D t m ∧ (m = 1 ∨ m < t) := by
  obtain ⟨ps,he,rfl⟩ := occurrence h
  exact packing R.P R.prime R.z true R.D R.level he

def key (R : RosserCut) (t : ℕ) :=
  if h : raw R t ≠ 0 then Nat.find (candidates h) else 0

theorem key_spec (h : raw R t ≠ 0) : Anchor R.D t (key R t) ∧ (key R t = 1 ∨ key R t < t) := by
  rw [key,dif_pos h]; exact Nat.find_spec (candidates h)

theorem initial_packet (h : raw R t ≠ 0) (hs : (t:ℝ)^2 ≤ R.D) : key R t = 1 := by
  have hp := (key_spec h).1.pos
  have hu : key R t ≤ 1 := by
    rw [key,dif_pos h]
    exact Nat.find_min' (candidates h) ⟨one_anchor hs,Or.inl rfl⟩
  omega

def packet (R : RosserCut) (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if key R n = m then raw R n else 0,by
    have h : raw R 0 = 0 := by
      by_contra ne
      exact (lt_irrefl _) (support ne).1
    simp [h]⟩

theorem value (R : RosserCut) (m t : ℕ) :
    packet R m t = if key R t = m then raw R t else 0 := rfl

theorem packet_well (R : RosserCut) (m : ℕ) : WellFactorable R.D (packet R m) := by
  apply Scheme13PacketSplit.well (m:=m)
  · intro n
    rw [value,Real.norm_eq_abs]
    split
    · exact abs_rosserCoefficient_le_one _ _ _ _ _
    · norm_num
  · intro t h
    rw [value] at h
    split at h
    · subst m; exact (key_spec h).1
    · contradiction

/-- A dependent result keeps the convolution certificate on the very
coefficient that is inserted into each remainder. -/
def piece (R : RosserCut) (K m : ℕ) :
    {f : ArithmeticFunction ℝ // WellFactorable R.D f ∧ Admissible R.D f} :=
  ⟨contracted K (packet R m),contracted_well_factorable K (packet_well R m),
    contracted_admissible K (Scheme13PacketSplit.admissible R.level.le (packet_well R m))⟩

theorem piece_value (R : RosserCut) (K m t : ℕ) :
    (piece R K m).val t = if key R t = m then coeff R (retain K) t else 0 := by
  rw [coeff_retain]
  change contracted K (packet R m) t = _
  rw [contracted_apply,value]; unfold raw
  split <;> ring

def aggregate (R : RosserCut) (K t : ℕ) :=
  ∑ m ∈ Icc 1 ⌊R.D⌋₊, (piece R K m).val t

theorem recover (R : RosserCut) (K t : ℕ) :
    aggregate R K t = coeff R (retain K) t := by
  simp only [aggregate,piece_value,Finset.sum_ite_eq]
  by_cases h : raw R t = 0
  · rw [coeff_retain,show rosserCoefficient R.P R.z true R.D t = 0 from h]; simp
  have key_ok := (key_spec h).1
  have ht := support h
  exact if_pos (mem_Icc.mpr ⟨key_ok.pos, (Nat.le_of_dvd ht.1 key_ok.divides).trans
    (Nat.le_floor ht.2.le)⟩)

end
end Erdos287.Scheme13Packets
