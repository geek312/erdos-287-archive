import Erdos287.Scheme16LongEnergy
import Erdos287.Scheme16TypeIILines
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

variable {x y : Entry} {A r V H T : ℕ} {S : Finset Entry}

def pair (x : Entry) := (x.n,x.m)
def factor (r : ℕ) (k : ℕ × ℕ × ℕ) : ℝ := ((k.2.1/r).divisors.card:ℝ)
def block (A r : ℕ) (S : Finset Entry) (x : Entry) :=
  S.filter fun y => key A r y = key A r x ∧ pair y = pair x

theorem factor_key (hr : 0 < r) (x : Entry) :
    factor r (key A r x) = ((x.n*x.m).divisors.card:ℝ) := by
  simp only [factor,key,Nat.mul_div_cancel_left _ hr]

theorem factor_bound (hr : 0 < r) (rows : ∀ x ∈ S, Off V H T x) (k : ℕ × ℕ × ℕ) :
    (((S.filter (fun x => key A r x = k)).image pair).card : ℝ) ≤ factor r k := by
  unfold factor
  apply Nat.cast_le.mpr
  have eq (z : ℕ × ℕ) (hz : z ∈ (S.filter (fun x => key A r x = k)).image pair) :
      z.1*z.2 = k.2.1/r ∧ 0 < z.1 ∧ 0 < z.2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h,e⟩ := mem_filter.mp hx
    rw [←e]
    exact ⟨(Nat.mul_div_cancel_left _ hr).symm,(rows _ h).np,(rows _ h).mp⟩
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨a,b,c⟩ := eq z hz
    rw [←a]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos b c).ne'⟩
  intro x hx y hy he
  obtain ⟨a,b,_⟩ := eq x hx
  exact Prod.ext he (Nat.mul_left_cancel b (a.trans (by rw [he,(eq _ hy).1])))

def Dominates (P : Packet) (S : Finset Entry) (A r : ℕ) (C : ℝ) :=
  ∀ w ∈ Icc 1 ⌊P.W⌋₊, ∀ u ∈ window P.U, ∀ v ∈ window P.V,
    ‖P.b w u v‖ ≤ C * ((S.filter (fun x => key A r x = (w,u,v))).card : ℝ)

theorem squared (P : Packet) {C : ℝ} (hr : 0 < r)
    (rows : ∀ x ∈ S, Off V H T x) (dom : Dominates P S A r C) :
    normSq P ≤ C^2 * ∑ x ∈ S,
      ((x.n*x.m).divisors.card:ℝ) * (block A r S x).card := by
  have b := Scheme16Long.weighted_energy P S (key A r) pair C (factor r)
    (fun _ => Nat.cast_nonneg _) dom (factor_bound hr rows)
  simpa only [factor_key hr,block] using b

theorem bucket_inj (p : 0 < x.n) (line : Line x y)
    (e : x.h / (x.n/x.n.gcd x.m) = y.h / (x.n/x.n.gcd x.m)) : x = y := by
  let g := x.n.gcd x.m
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ p
  have div : x.n/g ∣ Nat.dist x.h y.h := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_right
    apply (Nat.dvd_of_mul_dvd_mul_left gp)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact line.divides
  apply line.unique p
  have cp := Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left x.n x.m)) gp
  by_contra h
  have lo := Nat.le_of_dvd (Nat.dist_pos_of_ne h) div
  have u := Nat.lt_mul_div_succ x.h cp
  have v := Nat.lt_mul_div_succ y.h cp
  have a := Nat.mul_div_le x.h (x.n/g)
  have b := Nat.mul_div_le y.h (x.n/g)
  change x.h / (x.n/g) = y.h / (x.n/g) at e
  rw [Nat.mul_succ,e] at u
  rw [Nat.mul_succ] at v
  rw [e] at a
  unfold Nat.dist at lo
  unfold g at *
  omega

end
end Erdos287.Scheme16TypeII
