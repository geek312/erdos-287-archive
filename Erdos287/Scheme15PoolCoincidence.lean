import Erdos287.Scheme15PoolPath
import Erdos287.Scheme15Lattice

/-! All points on a good path yield the same rounded multiple. A single
change of the first coordinate then tests an arbitrary prime power. -/
namespace Erdos287.Scheme15Pool
open Finset
noncomputable section
set_option maxHeartbeats 1800000

variable {M q : ℕ} {h : ℤ} {c : ℝ} {A B E T : Finset ℕ} {x y z : Quad}

def fits (M : ℕ) (h : ℤ) (q : ℕ) (z : Quad) : Prop := close M h (prod4 z q)

theorem product_range (base : SupplyBox M q c A B) (mem : z ∈ box A B) :
    0 < prod4 z q ∧ prod4 z q ≤ M := by
  obtain ⟨l,u,_⟩ := base.2.2.2.2.2 z mem
  exact ⟨Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt l),u.le⟩

theorem path_value (mp : 1000000000000 ≤ M)
    (base : SupplyBox M 1 c A B) (hx : x ∈ box A B) (hy : y ∈ box A B)
    (ok : path (fits M h 1) x y) :
    near h (prod4 x 1) = near h (prod4 y 1) := by
  have rng := fun i => product_range base (step_mem i hx hy)
  have bound (i j : Fin 5) (a b e : ℕ)
      (la : 9/10*(M:ℝ)^((1:ℝ)/4) < a)
      (lb : 9/10*(M:ℝ)^((1:ℝ)/4) < b)
      (le : 9/10*(M:ℝ)^((1:ℝ)/4) < e)
      (di : a*b*e ∣ prod4 (step i x y) 1) (dj : a*b*e ∣ prod4 (step j x y) 1) :
      near h (prod4 (step i x y) 1) = near h (prod4 (step j x y) 1) :=
    coincide mp (rng i).1 (rng i).2 (rng j).1 (rng j).2 la lb le di dj (ok i) (ok j)
  simp only [box,mem_product] at hx hy
  have la := (base.2.2.2.1 _ hy.1).1
  rw [Nat.cast_one,one_mul] at la
  have tail := fun a ha => (base.2.2.2.2.1 a ha).1
  have p := bound 0 1 x.2.1 x.2.2.1 x.2.2.2 (tail _ hx.2.1) (tail _ hx.2.2.1) (tail _ hx.2.2.2)
  have r := bound 1 2 y.1 x.2.2.1 x.2.2.2 la (tail _ hx.2.2.1) (tail _ hx.2.2.2)
  have s := bound 2 3 y.1 y.2.1 x.2.2.2 la (tail _ hy.2.1) (tail _ hx.2.2.2)
  have t := bound 3 4 y.1 y.2.1 y.2.2.1 la (tail _ hy.2.1) (tail _ hy.2.2.1)
  refine (p ⟨x.1,?_⟩ ⟨y.1,?_⟩).trans ((r ⟨x.2.1,?_⟩ ⟨y.2.1,?_⟩).trans
    ((s ⟨x.2.2.1,?_⟩ ⟨y.2.2.1,?_⟩).trans (t ⟨x.2.2.2,?_⟩ ⟨y.2.2.2,?_⟩)))
  all_goals norm_num [prod4,step] <;> ring

theorem common_dvd (mp : 1000000000000 ≤ M)
    (base : SupplyBox M 1 c A B) (hx : x ∈ box A B)
    (sub : T ⊆ B) (cond : SupplyBox M q c E T)
    (hz : z ∈ box E T) (fz : fits M h q z)
    {a : ℕ} (ha : a ∈ A) (ok : path (fits M h 1) x (a,z.2)) :
    (q:ℤ) ∣ near h (prod4 x 1) := by
  have t := hz
  simp only [box,mem_product] at t
  have hy : (a,z.2) ∈ box A B := by
    simp only [box,mem_product]
    exact ⟨ha,sub t.2.1,sub t.2.2.1,sub t.2.2.2⟩
  have u := product_range base hy
  have v := product_range cond hz
  have tail := fun b hb => (cond.2.2.2.2.1 b hb).1
  have d₁ : z.2.1*z.2.2.1*z.2.2.2 ∣ prod4 (a,z.2) 1 := ⟨a,by simp [prod4];ring⟩
  have d₂ : z.2.1*z.2.2.1*z.2.2.2 ∣ prod4 z q := ⟨q*z.1,by unfold prod4;ring⟩
  have mid : near h (prod4 (a,z.2) 1) = near h (prod4 z q) :=
    coincide mp u.1 u.2 v.1 v.2 (tail _ t.2.1) (tail _ t.2.2.1)
      (tail _ t.2.2.2) d₁ d₂ (ok 4) fz
  rw [path_value mp base hx hy ok,mid]
  have div : q ∣ prod4 z q := ⟨z.1*z.2.1*z.2.2.1*z.2.2.2,by unfold prod4; ring⟩
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr div) _

end
end Erdos287.Scheme15Pool
