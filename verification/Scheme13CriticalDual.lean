import verification.Scheme13WindowDual
import verification.Scheme13ParameterLimit

/-! A sharp threshold for the single-window geometry and the
within-group second-moment test, including nonuniform centres. -/
namespace Erdos287.Scheme13CriticalDual
open Finset Real Scheme13WindowDual Scheme13ParameterLimit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {G d : ℕ} {θ E μ β : ℝ}

def Sparse (E : ℝ) (c : Fin G → ℝ) (I : Finset (Fin G)) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬(1 < c y-c x ∧ c y-c x < E)

def Capacity (E : ℝ) (c : Fin G → ℝ) (d : ℕ) :=
  ∀ I, Sparse E c I → I.card ≤ d

theorem upper (he : 0 ≤ E) {c : Fin G → ℝ} (h : Capacity E c d) :
    (G:ℝ) ≤ (1+E)*d :=
  count he c fun I s => h I fun x hx y hy b => s x hx y hy ⟨b.1.le,b.2.le⟩

theorem necessary (he : 0 ≤ E) (hp : 0 < θ) {c : Fin G → ℝ} (h : Capacity E c d)
    (u : 2*(d:ℝ) < G*θ) : 2/(1+E) < θ := by
  have q := u.trans_le (mul_le_mul_of_nonneg_right (upper he h) hp.le)
  rw [div_lt_iff₀ (by positivity : 0 < 1+E)]
  by_contra! bad
  linarith only [q,mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg (α:=ℝ) d)]

theorem moment_obstruction (he : 0 ≤ E) (hp : 0 < θ) {c : Fin G → ℝ}
    (h : Capacity E c d) (hm : 0 < μ) (hβ : 2/θ ≤ β)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) : 2/(1+E) < θ := by
  have b : (d:ℝ)*β < G :=
    lt_of_mul_lt_mul_right (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) G)] : (d:ℝ)*β*μ < G*μ) hm.le
  apply necessary he hp h
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right b hp)
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hβ) (Nat.cast_nonneg (α:=ℝ) d)]

theorem equally_spaced (he : 0 < E) (hg : 2*d ≤ G) (hi : (G:ℝ) < (1+E)*d) :
    ∃ c : Fin G → ℝ, StrictMono c ∧ Capacity E c d := by
  have h : ((G-d:ℕ):ℝ) / E < d := by
    rw [Nat.cast_sub (by omega : d ≤ G),div_lt_iff₀ he]
    linarith
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have tp : 0 < t := lt_of_le_of_lt (by positivity) ht
  let c : Fin G → ℝ := fun i => i.val/t
  refine ⟨c,fun _ _ e => div_lt_div_of_pos_right (Nat.cast_lt.mpr e) tp,?_⟩
  intro I a
  have no (x y : Fin G) (hx : x ∈ I) (hy : y ∈ I) (xy : x.val ≤ y.val)
      (u : Scheme5.ValidDiff G d x y) : False := by
    rw [Scheme5.ValidDiff,Nat.dist_eq_sub_of_le xy] at u
    have lo : (d:ℝ) ≤ ((y.val-x.val:ℕ):ℝ) := by exact_mod_cast u.1
    have hi' : ((y.val-x.val:ℕ):ℝ) ≤ (G-d:ℕ) := by exact_mod_cast u.2
    rw [Nat.cast_sub xy] at lo hi'
    apply a x hx y hy
    unfold c
    rw [← sub_div,lt_div_iff₀ tp,div_lt_iff₀ tp]
    constructor <;> linarith only [ht',lo,hi',(div_lt_iff₀ he).mp ht]
  apply Scheme5.cyclic_independence_bound hg
  intro x hx y hy u
  rcases le_total x.val y.val with xy|yx
  · exact no x y hx hy xy u
  · exact no y x hy hx yx (by simpa only [Scheme5.ValidDiff,Nat.dist_comm x.val y.val] using u)

theorem threshold_iff (he : 0 < E) (hp : 0 < θ) (hu : θ ≤ 1) :
    2/(1+E) < θ ↔ ∃ G d : ℕ, ∃ c : Fin G → ℝ, StrictMono c ∧ Capacity E c d ∧
      2*(d:ℝ) < G*θ := by
  constructor
  · intro h
    have h' : 2/θ < 1+E := by
      rw [div_lt_iff₀ hp,mul_comm _ θ]
      exact (div_lt_iff₀ (by positivity)).mp h
    obtain ⟨G,d,_,hg,lo,hi⟩ := counts hp hu h'
    obtain ⟨c,mono,t⟩ := equally_spaced he hg hi
    exact ⟨G,d,c,mono,t,lo⟩
  · rintro ⟨G,d,c,_,a,b⟩
    exact necessary he.le hp a b

end
end Erdos287.Scheme13CriticalDual
