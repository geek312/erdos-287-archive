import Mathlib

/-! The exponent layers of each prime are sorted by the nonempty subsets
of coordinates on which that layer occurs. This encoding remembers the
tuple and transforms its lcm into a product of bounded integers. -/
namespace Erdos287.Scheme12LcmBudget
open Finset
variable {h : ℕ} {k : Fin h → ℕ}

def layers (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.primeFactors ×ˢ range n).filter fun x => x.2 < n.factorization x.1

private theorem mem_layers {n : ℕ} (hn : n ≠ 0) (x : ℕ × ℕ) :
    x ∈ layers n ↔ x.2 < n.factorization x.1 := by
  refine ⟨fun u => (mem_filter.mp u).2,fun v => mem_filter.mpr ⟨?_,v⟩⟩
  refine mem_product.mpr ⟨?_,mem_range.mpr (v.trans (Nat.factorization_lt _ hn))⟩
  rw [← Nat.support_factorization,Finsupp.mem_support_iff]
  exact (Nat.zero_le _ |>.trans_lt v).ne'

private theorem prod_layers {n : ℕ} (hn : n ≠ 0) :
    (∏ x ∈ layers n, x.1) = n := by
  rw [prod_finset_product (layers n) n.primeFactors (fun p => range (n.factorization p)) ?_]
  · simp only [prod_const,card_range]
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  · intro x
    rw [mem_range]
    exact ⟨fun u => ⟨(mem_product.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩,
      fun v => (mem_layers hn x).mpr v.2⟩

def slots (h : ℕ) : Finset (Finset (Fin h)) := univ.erase ∅

def owners (k : Fin h → ℕ) (x : ℕ × ℕ) : Finset (Fin h) :=
  univ.filter fun i => x.2 < (k i).factorization x.1

def bucket (k : Fin h → ℕ) (s : Finset (Fin h)) : ℕ :=
  ∏ x ∈ layers (univ.lcm k) with owners k x = s, x.1

theorem reconstruct (hk : ∀ i, k i ≠ 0) (i : Fin h) :
    (∏ s ∈ slots h with i ∈ s, bucket k s) = k i := by
  have hl : univ.lcm k ≠ 0 := lcm_ne_zero_iff.mpr fun j _ => hk j
  have hd := (Nat.factorization_le_iff_dvd (hk i) hl).mpr (dvd_lcm (f:=k) (mem_univ i))
  unfold bucket
  rw [prod_fiberwise_eq_prod_filter]
  refine Eq.trans ?_ (prod_layers (hk i))
  apply prod_congr _ (fun _ _ => rfl)
  ext x
  rw [mem_filter,mem_layers hl,mem_filter,mem_layers (hk i)]
  have he : i ∈ owners k x ↔ x.2 < (k i).factorization x.1 := by simp [owners]
  refine ⟨fun u => he.mp u.2.2,fun v => ⟨v.trans_le (hd x.1),?_,he.mpr v⟩⟩
  exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨i,he.mpr v⟩,mem_univ _⟩

theorem bucket_product (hk : ∀ i, k i ≠ 0) :
    (∏ s ∈ slots h, bucket k s) = univ.lcm k := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hl : univ.lcm k ≠ 0 := lcm_ne_zero_iff.mpr fun j _ => hk j
    unfold bucket
    rw [prod_fiberwise_eq_prod_filter]
    exact (prod_dvd_prod_of_subset _ _ Prod.fst (filter_subset _ _)).trans
      (dvd_of_eq (prod_layers hl))
  · apply Finset.lcm_dvd
    intro i _
    exact (dvd_of_eq (reconstruct hk i).symm).trans
      (prod_dvd_prod_of_subset _ _ (bucket k) (filter_subset _ _))

theorem bucket_dvd (hk : ∀ i, k i ≠ 0) {i : Fin h} {s : Finset (Fin h)}
    (hi : i ∈ s) : bucket k s ∣ k i := by
  refine dvd_trans ?_ (dvd_of_eq (reconstruct hk i))
  apply dvd_prod_of_mem
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨i,hi⟩,mem_univ _⟩,hi⟩

def encode (k : Fin h → ℕ) (s : ↥(slots h)) : ℕ := bucket k s.val

theorem encode_injective {j : Fin h → ℕ} (hk : ∀ i, k i ≠ 0) (hj : ∀ i, j i ≠ 0)
    (e : encode k = encode j) : k = j := by
  funext i
  refine (reconstruct hk i).symm.trans (Eq.trans ?_ (reconstruct hj i))
  exact prod_congr rfl fun s hs => congrFun e ⟨s,(mem_filter.mp hs).1⟩

theorem slot_count (h : ℕ) : Fintype.card ↥(slots h) = 2^h-1 := by
  simp [slots]

theorem lcm_budget (h Y : ℕ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin h => Icc 1 Y), 1/((univ.lcm k:ℕ):ℝ)) ≤
    (∑ n ∈ Icc 1 Y, 1/(n:ℝ))^(2^h-1) := by
  let A := Fintype.piFinset (fun _ : Fin h => Icc 1 Y)
  let B := Fintype.piFinset (fun _ : ↥(slots h) => Icc 1 Y)
  let F (u : ↥(slots h) → ℕ) := ∏ s, 1/(u s:ℝ)
  have hb {k : Fin h → ℕ} (hk : k ∈ A) (i : Fin h) : 1 ≤ k i ∧ k i ≤ Y :=
    mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  have nz {k : Fin h → ℕ} (hk : k ∈ A) (i : Fin h) : k i ≠ 0 := Nat.ne_of_gt (hb hk i).1
  have inj : Set.InjOn (encode (h:=h)) (↑A : Set (Fin h → ℕ)) := by
    intro k hk j hj
    exact encode_injective (nz hk) (nz hj)
  have sub : A.image encode ⊆ B := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    apply Fintype.mem_piFinset.mpr
    intro s
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp s.property).1
    have hd : encode k s ∣ k i := bucket_dvd (nz hk) hi
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (hb hk i).1,
      (Nat.le_of_dvd (hb hk i).1 hd).trans (hb hk i).2⟩
  calc
    _ = ∑ u ∈ A.image encode, F u := by
      rw [sum_image inj]
      refine sum_congr rfl fun k hk => ?_
      have e : (∏ s, encode k s) = univ.lcm k :=
        (prod_coe_sort (slots h) (bucket k)).trans (bucket_product (nz hk))
      unfold F
      rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,e]
    _ ≤ ∑ u ∈ B, F u :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun _ _ => by positivity
    _ = ∏ _s : ↥(slots h), ∑ n ∈ Icc 1 Y, 1/(n:ℝ) :=
      (prod_univ_sum (fun _ : ↥(slots h) => Icc 1 Y)
        (fun _ (n:ℕ) => 1/(n:ℝ))).symm
    _ = _ := by rw [prod_const,card_univ,slot_count]

theorem lcm_log_budget (h Y : ℕ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin h => Icc 1 Y), 1/((univ.lcm k:ℕ):ℝ)) ≤
    (1 + Real.log Y)^(2^h-1) := by
  apply (lcm_budget h Y).trans
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity)
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log Y

end Erdos287.Scheme12LcmBudget

