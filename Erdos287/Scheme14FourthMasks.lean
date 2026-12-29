import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Erdos287.Scheme13System

/-!
For a prime p in the lcm of four entries, record the nonempty subset of
entries divisible by p. For nonsquarefree entries use one such subset at
each p-adic level. Multiplying primes assigned to each of the 15 subsets
gives both the lcm and all four entries as subproducts.
-/
namespace Erdos287.Scheme14FourthMoment
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*}

abbrev Mask := ↥((univ : Finset (Finset (Fin 4))).erase ∅)

theorem masks_card : Fintype.card Mask = 15 := by
  rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset, Fintype.card_fin]
  decide

def freq (d : Fin 4 → ι → ℕ) (i : ι) := univ.lcm (fun j => d j i)

def active (d : Fin 4 → ι → ℕ) (i : ι) (p l : ℕ) : Finset (Fin 4) :=
  univ.filter (fun j => l < (d j i).factorization p)

def mask (d : Fin 4 → ι → ℕ) (i : ι) (p l : ℕ) : Mask :=
  if h : (active d i p l).Nonempty then
    ⟨_, mem_erase.mpr ⟨h.ne_empty,mem_univ _⟩⟩
  else ⟨{0},mem_erase.mpr ⟨singleton_ne_empty _,mem_univ _⟩⟩

def encode (d : Fin 4 → ι → ℕ) (x : ι × Mask) : ℕ :=
  ∏ p ∈ (freq d x.1).primeFactors,
    ∏ l ∈ range ((freq d x.1).factorization p) with mask d x.1 p l = x.2, p

variable {d : Fin 4 → ι → ℕ}

theorem mask_mem {i : ι} {p l : ℕ} (hd : ∀ j, d j i ≠ 0)
    (hl : l < (freq d i).factorization p) (j : Fin 4) :
    j ∈ (mask d i p l).val ↔ l < (d j i).factorization p := by
  rw [freq, Finset.factorization_lcm (fun j _ => hd j)] at hl
  obtain ⟨k,_,hk⟩ := Finset.lt_sup_iff.mp hl
  have h : (active d i p l).Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  rw [mask,dif_pos h]
  simp [active]

theorem decode_lcm (i : ι) (hd : ∀ j, d j i ≠ 0) :
    (∏ m : Mask, encode d (i,m)) = freq d i := by
  have h : freq d i ≠ 0 := lcm_ne_zero_iff.mpr (fun j _ => hd j)
  unfold encode
  simp only
  rw [prod_comm]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h).symm
  apply prod_congr rfl
  intro p _
  rw [prod_fiberwise _ (mask d i p) (fun _ => p),prod_const,card_range]

theorem decode_entry (i : ι) (j : Fin 4) (hd : ∀ j, d j i ≠ 0) :
    (∏ m : Mask with j ∈ m.val, encode d (i,m)) = d j i := by
  have h : freq d i ≠ 0 := lcm_ne_zero_iff.mpr (fun j _ => hd j)
  have dvd : d j i ∣ freq d i := dvd_lcm (f:=fun a => d a i) (mem_univ _)
  unfold encode
  simp only
  rw [prod_comm]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (hd j)).symm
  refine Eq.trans ?_ (prod_subset (Nat.primeFactors_mono dvd h) ?_).symm
  · refine prod_congr rfl fun p _ => ?_
    let s := range ((freq d i).factorization p)
    let t := range ((d j i).factorization p)
    have le : t ⊆ s := range_mono ((Nat.factorization_le_iff_dvd (hd j) h).mpr dvd p)
    have hm : ∀ l ∈ t, mask d i p l ∈ univ.filter (fun m : Mask => j ∈ m.val) :=
      fun l hl => mem_filter.mpr ⟨mem_univ _,(mask_mem hd (mem_range.mp (le hl)) j).mpr
        (mem_range.mp hl)⟩
    calc
      _ = ∏ m : Mask with j ∈ m.val, ∏ l ∈ t with mask d i p l = m, p := by
        refine prod_congr rfl fun m hₘ => ?_
        refine prod_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_filter]
        exact ⟨fun ⟨hl,e⟩ => ⟨mem_range.mpr ((mask_mem hd (mem_range.mp hl) j).mp
          (e.symm ▸ (mem_filter.mp hₘ).2)),e⟩,fun ⟨hl,e⟩ => ⟨le hl,e⟩⟩
      _ = p ^ (d j i).factorization p := by
        rw [prod_fiberwise_of_maps_to hm (fun _ => p),prod_const,card_range]
  · intro p hp hn
    have nd : ¬p ∣ d j i := fun v => hn (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1,v,hd j⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]

theorem encode_inj {e : Fin 4 → ι → ℕ} (hd : ∀ j i, d j i ≠ 0)
    (he : ∀ j i, e j i ≠ 0) (eq : encode d = encode e) : d = e := by
  funext j i
  rw [← decode_entry i j (fun j => hd j i),← decode_entry i j (fun j => he j i),eq]

theorem encode_prod [Fintype ι] (hd : ∀ j i, d j i ≠ 0) :
    (∏ x, encode d x) = ∏ i, freq d i := by
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => decode_lcm i fun j => hd j i

end
end Erdos287.Scheme14FourthMoment
