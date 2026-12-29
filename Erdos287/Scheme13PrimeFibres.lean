import Erdos287.Scheme11Entropy

/-! A second entropy step. For a fixed large prime one only needs to
record the distinct reciprocal sum of its cofactors. -/
namespace Erdos287.Scheme13PrimeFibres
open Finset Real Erdos287GapTheory Scheme11Entropy
open private rational_grid from Erdos287.Scheme11Entropy
open scoped Classical
noncomputable section
variable {t n : ℕ}

theorem large_mem (h : n ∈ rough t) : ∃ p ∈ large t 1, p ∣ n := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨e,cut⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp e
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨by rw [Nat.div_one]; exact h₁.trans (Nat.div_le_self _ _),h₂⟩,cut⟩,dvd_mul_right _ _⟩

theorem design {R : Finset ℕ} (hr : R ⊆ rough t) (hb : R ⊆ Icc 1 t) :
    ∃ V : ℕ → ℚ, (∀ p ∈ large t 1, V p ∈ distinctSubsetSums (t/p)) ∧
      reciprocals R = ∑ p ∈ large t 1, V p / (p:ℚ) := by
  choose! P valid dvd using (fun n (h : n ∈ R) => large_mem (hr h))
  let B (p : ℕ) := R.filter fun n => P n = p
  let S (p : ℕ) := (B p).image (· / p)
  have good (p : ℕ) (n : ℕ) (h : n ∈ B p) : n ∈ R ∧ p ∣ n := by
    obtain ⟨hn,rfl⟩ := mem_filter.mp h
    exact ⟨hn,dvd n hn⟩
  refine ⟨fun p => reciprocals (S p),?_,?_⟩
  · intro p hp
    refine mem_image.mpr ⟨S p,mem_powerset.mpr ?_,rfl⟩
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨h,d⟩ := good p n hn
    obtain ⟨l,u⟩ := mem_Icc.mp (hb h)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d)
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos,Nat.div_le_div_right u⟩
  · unfold reciprocals
    rw [← sum_fiberwise_of_maps_to valid]
    refine sum_congr rfl fun p hp => ?_
    have inj : Set.InjOn (fun n => n / p) ↑(B p) := by
      intro a h b e eq
      have w := congrArg (fun n => n*p) eq
      exact (Nat.div_mul_cancel (good p a h).2).symm.trans
        (w.trans (Nat.div_mul_cancel (good p b e).2))
    change (∑ n ∈ B p, (1:ℚ)/n) = (∑ m ∈ S p, (1:ℚ)/m) / p
    rw [show S p = (B p).image (· / p) from rfl,sum_image inj,sum_div]
    refine sum_congr rfl fun n hn => ?_
    change 1/(n:ℚ) = 1 / ((n/p:ℕ):ℚ) / p
    have eq : ((n/p:ℕ):ℚ) * p = (n:ℚ) := by exact_mod_cast Nat.div_mul_cancel (good p n hn).2
    calc
      _ = 1 / (((n/p:ℕ):ℚ) * p) := by rw [eq]
      _ = _ := by ring

theorem fibre_bound (ht : 1 < t) :
    (distinctSubsetSums t).card ≤ ((t+1)*4^(3*cutoff t))*
      ∏ p ∈ large t 1, (distinctSubsetSums (t/p)).card := by
  let D := (Nat.lcmUpto (cutoff t))^3
  let A := large t 1
  let J := range (t*D+1) ×ˢ Fintype.piFinset
    (fun p : ↥A => distinctSubsetSums (t/p.val))
  have sub : distinctSubsetSums t ⊆ J.image (fun u =>
      (u.1:ℚ)/D + ∑ p : ↥A, u.2 p / (p.val:ℚ)) := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    have h := mem_powerset.mp hS
    obtain ⟨a,ha,e⟩ := rational_grid (D:=D) (pow_pos (Nat.lcmUpto_pos _) _)
      ((sdiff_subset : S \ rough t ⊆ S).trans h)
      (fun n hn => smooth_dvd ht (h (mem_sdiff.mp hn).1) (mem_sdiff.mp hn).2)
    obtain ⟨V,hV,eV⟩ := design (R:=S ∩ rough t) inter_subset_right
      (inter_subset_left.trans h)
    refine mem_image.mpr ⟨(a,fun p : ↥A => V p),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ha),Fintype.mem_piFinset.mpr
        (fun p => hV _ p.property)⟩,?_⟩
    change (a:ℚ)/D + (∑ p : ↥A, V p / (p.val:ℚ)) = reciprocals S
    rw [← e,sum_coe_sort A (fun p => V p / (p:ℚ)),← eV]
    unfold reciprocals
    rw [← sum_union (Disjoint.mono_right inter_subset_right sdiff_disjoint),sdiff_union_inter]
  have top : D ≤ 4^(3*cutoff t) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (lcmUpto_le_four_pow _) _
  apply (card_le_card sub).trans
  apply card_image_le.trans
  unfold J
  rw [card_product,card_range,Fintype.card_piFinset,
    prod_coe_sort A (fun p => (distinctSubsetSums (t/p)).card)]
  apply Nat.mul_le_mul_right
  rw [add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ top) (Nat.one_le_pow _ _ (by decide))

def entropy (t : ℕ) := log ((distinctSubsetSums t).card:ℝ)

theorem size_pos (u : ℕ) : 0 < ((distinctSubsetSums u).card:ℝ) := by
  exact_mod_cast (card_pos.mpr ⟨reciprocals ∅,mem_image.mpr
    ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩ : 0 < (distinctSubsetSums u).card)

theorem log_split (ht : 1 < t) :
    entropy t ≤ 8*(t/log t) + ∑ p ∈ large t 1, entropy (t/p) := by
  have tp : 0 < (t:ℝ) := by positivity
  have ll := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  have h := log_le_log (size_pos t) (Nat.cast_le.mpr (fibre_bound ht) :
    ((distinctSubsetSums t).card:ℝ) ≤ _)
  push_cast at h
  have pp : 0 < (∏ p ∈ large t 1, ((distinctSubsetSums (t/p)).card:ℝ)) :=
    prod_pos fun p _ => size_pos _
  rw [log_mul (by positivity) pp.ne',log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_mul,Nat.cast_ofNat,log_prod (fun _ _ => (size_pos _).ne')] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have small : (cutoff t:ℝ) ≤ t/log t := Nat.floor_le (by positivity)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have root : log t ≤ √(t:ℝ) := by
    have sq := sqrt_pos_of_pos tp
    have u := log_le_sub_one_of_pos (show 0 < √(t:ℝ)/2 by positivity)
    rw [log_div sq.ne' (by norm_num),log_sqrt tp.le] at u
    linarith [log_two_lt_d9]
  have lb : log t ≤ t/log t :=
    (le_div_iff₀ ll).mpr ((mul_self_le_mul_self ll.le root).trans (mul_self_sqrt tp.le).le)
  have lc : log ((t:ℝ)+1) ≤ 2*((t:ℝ)/log t) := by
    have z := log_le_log (by positivity : (0:ℝ)<t+1)
      (show (t:ℝ)+1 ≤ 2*t by linarith [show 1 ≤ (t:ℝ) by exact_mod_cast ht.le])
    rw [log_mul (by norm_num) tp.ne'] at z
    have h2 := log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast (show 2 ≤ t from ht) : (2:ℝ) ≤ t)
    linarith only [z,h2,lb]
  linarith only [lc,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) (cutoff t)),small]

theorem trivial_bound (j : ℕ) : entropy j ≤ j := by
  have h : (distinctSubsetSums j).card ≤ 2^j :=
    card_image_le.trans (by simp)
  have u := log_le_log (size_pos j) (Nat.cast_le.mpr h)
  push_cast at u
  rw [log_pow] at u
  exact u.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))


end
end Erdos287.Scheme13PrimeFibres
