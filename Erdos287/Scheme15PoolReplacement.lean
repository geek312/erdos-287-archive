import Erdos287.Scheme15PoolPath

/-! A replacement sees the same typical near multiple. The cost count
for the conditional box need not be summed over the prime powers. -/
namespace Erdos287.Scheme15Pool
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {A B E T S : Finset ℕ} {M q : ℕ} {c ε : ℝ} {ok test : Quad → Prop}

theorem tolerances (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ 5*ε < c ∧ 10*ε < (c-ε)*c := by
  let ε := c^2 / (20 + 10*c)
  have hp : 0 < ε := by unfold ε; positivity
  have eq : ε*(20+10*c) = c^2 := by unfold ε; field_simp
  refine ⟨ε,hp,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hc.le
    nlinarith [mul_pos hc hp]
  · nlinarith [mul_pos hc hp]

theorem typical (hm : 0 < M) (hc : 0 < c) (he : 5*ε < c)
    (data : SupplyBox M 1 c A B)
    (loss : ((rejects A B ok).card:ℝ) ≤ ε*M) :
    ∃ x ∈ box A B, ok x ∧ ((rejects A B (path ok x)).card:ℝ) ≤ 5*ε*M := by
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have low : c*M ≤ ((box A B).card:ℝ) := by
    simpa only [Nat.cast_one,div_one,box] using data.1
  have many : (box A B).Nonempty := card_pos.mp
    (Nat.cast_pos.mp ((mul_pos hc mp).trans_le low))
  obtain ⟨x,hx,hc'⟩ := anchor ok many
  have bound : ((rejects A B (path ok x)).card:ℝ) ≤ 5*ε*M := by
    have a : ((rejects A B (path ok x)).card:ℝ) ≤ 5*(rejects A B ok).card := by
      exact_mod_cast hc'
    linarith only [a,loss]
  refine ⟨x,hx,?_,bound⟩
  by_contra h
  have sub : box A B ⊆ rejects A B (path ok x) := by
    intro z hz
    exact mem_filter.mpr ⟨hz,fun e => h (e 0)⟩
  exact (mul_lt_mul_of_pos_right he mp).not_ge
    ((low.trans (Nat.cast_le.mpr (card_le_card sub))).trans bound)

private theorem price {C : Finset Quad} (sub : C ⊆ box E T) (tb : T ⊆ B)
    (avoid : ∀ z ∈ C, ∀ a ∈ A, ¬ok (a,z.2)) :
    C.card * A.card ≤ (rejects A B ok).card * E.card := by
  rw [← card_product,← card_product]
  refine card_le_card_of_injOn (fun z => ((z.2,z.1.2),z.1.1)) ?_ ?_
  · intro z hz
    obtain ⟨hC,hA⟩ := mem_product.mp hz
    have h := sub hC
    simp only [box,mem_product] at h
    refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,avoid _ hC _ hA⟩,h.1⟩
    simp only [box,mem_product]
    exact ⟨hA,tb h.2.1,tb h.2.2.1,tb h.2.2.2⟩
  · rintro ⟨⟨x,a⟩,b⟩ _ ⟨⟨y,r⟩,s⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2 h.1.2) h.1.1

private theorem impossible_price {V R X m u v w : ℝ}
    (mp : 0 < m) (xp : 0 < X) (qp : 0 < R) (cp : 0 < c)
    (cheap : 10*ε < (c-ε)*c)
    (good : (c-ε)*m/R ≤ V) (vp : 0 ≤ V) (wp : 0 ≤ w)
    (cost : w ≤ 5*ε*m) (paid : V*u ≤ w*v)
    (low : c*X ≤ u) (upper : v ≤ 2*X/R) : False := by
  have le := calc
    ((c-ε)*c)*(m*X/R) = (c-ε)*m/R*(c*X) := by ring
    _ ≤ V*(c*X) := mul_le_mul_of_nonneg_right good (mul_pos cp xp).le
    _ ≤ V*u := mul_le_mul_of_nonneg_left low vp
    _ ≤ w*v := paid
    _ ≤ w*(2*X/R) := mul_le_mul_of_nonneg_left upper wp
    _ ≤ (5*ε*m)*(2*X/R) := mul_le_mul_of_nonneg_right cost (by positivity)
    _ = (10*ε)*(m*X/R) := by ring
  exact (mul_lt_mul_of_pos_right cheap (by positivity : 0 < m*X/R)).not_ge le

theorem replacement (hm : 0 < M) (hq : 0 < q) (hc : 0 < c)
    (cheap : 10*ε < (c-ε)*c)
    (base : SupplyBox M 1 c A B)
    (cost : ((rejects A B ok).card:ℝ) ≤ 5*ε*M)
    (tb : T ⊆ B) (cond : SupplyBox M q c E T)
    (loss : ((rejects E T test).card:ℝ) ≤ ε*M/q) :
    ∃ z ∈ box E T, test z ∧ ∃ a ∈ A, ok (a,z.2) := by
  let C := (box E T).filter test
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have total : ((box E T).card:ℝ) = C.card + ((rejects E T test).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=box E T) (p:=test)).symm
  have good : (c-ε)*M/q ≤ (C.card:ℝ) := by
    have lo : c*M/q ≤ ((box E T).card:ℝ) := cond.1
    rw [sub_mul,sub_div]
    linarith only [lo,loss,total]
  by_contra! h
  have paid : (C.card:ℝ)*A.card ≤ (rejects A B ok).card*(E.card:ℝ) := by
    exact_mod_cast price (C:=C) (filter_subset _ _) tb
      (fun z hz => h z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  have low : c*(M:ℝ)^((1:ℝ)/4) ≤ A.card := by
    simpa only [Nat.cast_one,div_one] using base.2.1
  exact impossible_price mp (Real.rpow_pos_of_pos mp _) qp hc cheap good
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) cost paid low cond.2.2.1

end
end Erdos287.Scheme15Pool
