import Erdos287.Scheme12SparseGrid
import Erdos287.Scheme12FarAssembly
import Erdos287.Scheme7Construction

/-! A common Chinese remainder construction for any strictly increasing row
profile with integral divisibility and pairwise distinct secant slopes.
It treats all cross-row differences simultaneously. -/
namespace Erdos287.Scheme14FiveCRT
open Finset Scheme7 Scheme12ExplicitFar
open private base_bound outer_bound prod_bound from Erdos287.Scheme12SparseGrid
open private translate separate det_dvd from Erdos287.Scheme7Construction
open private lcmUpTo_eq from Erdos287.SharedBasic
noncomputable section

def edges (G : ℕ) := (univ : Finset (Fin G × Fin G)).filter (fun z => z.1 < z.2)


structure ArrayData {G : ℕ} (position : Fin G → ℕ) (n Δ H : ℕ) where
  site : Fin G → Fin n → ℕ
  bounds : ∀ g i, 0 < site g i ∧ site g i ≤ H
  withinRow : ∀ g, StrictMono (site g)
  acrossRows : ∀ g h, g < h → ∀ i j, site g i < site h j
  spec : ∀ g h, g < h → ∀ i j,
    let q := site h j - site g i
    let v := (position h - position g)*Δ
    q ∣ site g i ∧ 9999*v ≤ 10000*q ∧ 10000*q ≤ 10001*v

private theorem close {a u p t r j : ℕ} (ha : a ≤ t) (hp : 0 < p)
    (hu : u ≤ p*r+j) (hl : p*r ≤ u+j) (hr : 10000*(j+1) ≤ r) :
    9999*(p*(t*r)) ≤ 10000*(a+t*u) ∧ 10000*(a+t*u) ≤ 10001*(p*(t*r)) := by
  have h := Nat.mul_le_mul_left t hu
  have l := Nat.mul_le_mul_left t hl
  have e := Nat.mul_le_mul_left t (hr.trans (Nat.le_mul_of_pos_left _ hp))
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm t p, Nat.mul_left_comm t 10000] at h l e
  omega

set_option maxHeartbeats 2500000 in
theorem translate_all {G n B k j r y t e : ℕ}
    (position ordinate : Fin G → ℕ) (last : Fin G) (last_le : ∀ g, g ≤ last)
    (pm : StrictMono position) (bm : StrictMono ordinate)
    (pk : ∀ g, position g ≤ k) (bb : ∀ g, ordinate g ≤ B)
    (divisible : ∀ i h : Fin G, i < h → ordinate h - ordinate i ∣ ordinate last - ordinate i)
    (distinct_secants : ∀ i h : Fin G, i < h → ∀ j l : Fin G, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l)
    (np : 0 < n) (ep : 0 < e) (ed : (edges G).card = e)
    (hj : j = 2*G*n^2+1) (_pr : j < r)
    (ps : 2*B*j < r) (pl : 10000*(j+1) ≤ r) (ydef : y = k*r+j)
    (bt : B ≤ t) (ht : t = Nat.lcmUpto (B*y+1)) :
    Nonempty (ArrayData position n (t*r) (2*(B+t*y)^(e*n^2))) := by
  have tp : 0 < t := ht.symm ▸ Nat.lcmUpto_pos _
  have jl (g : Fin G) (i : Fin n) : jitter g i < j :=
    (jitter_lt g i).trans_le (by rw [hj]; exact Nat.le_succ _)
  let Y (g : Fin G) (i : Fin n) := position g*r + jitter g i
  let x (g : Fin G) (i : Fin n) := ordinate g + t*Y g i
  let z := B+t*y
  have yb (g : Fin G) (i : Fin n) : Y g i ≤ y :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ (pk g))
      (jl g i).le).trans_eq ydef.symm
  have xb (g : Fin G) (i : Fin n) : x g i ≤ z :=
    Nat.add_le_add (bb g) (Nat.mul_le_mul_left _ (yb g i))
  have ys (g h : Fin G) (gh : g < h) (i k : Fin n) :
      Y g i < Y h k ∧
      Y h k - Y g i < (position h-position g)*r+j ∧
      (position h-position g)*r < (Y h k - Y g i)+j := by
    have h₁ := Nat.mul_le_mul_right r (pm gh)
    rw [Nat.succ_mul] at h₁
    have ji := jl g i
    have jk := jl h k
    unfold Y; rw [Nat.sub_mul]; omega
  have xm (g h : Fin G) (gh : g < h) (i k : Fin n) : x g i < x h k :=
    Nat.add_lt_add_of_lt_of_le (bm gh) (Nat.mul_le_mul_left t (ys g h gh i k).1.le)
  have diff (g h : Fin G) (gh : g < h) (i k : Fin n) :
      x h k - x g i = ordinate h - ordinate g + t*(Y h k - Y g i) := by
    have bg := bm gh
    have yt := Nat.mul_le_mul_left t (ys g h gh i k).1.le
    unfold x; rw [Nat.mul_sub]; omega
  let S := edges G ×ˢ (univ : Finset (Fin n × Fin n))
  let a (e : (Fin G × Fin G) × (Fin n × Fin n)) := x e.1.1 e.2.1
  let q (e : (Fin G × Fin G) × (Fin n × Fin n)) := x e.1.2 e.2.2 - a e
  have good : ∀ e ∈ S, e.1.1 < e.1.2 :=
    fun _ h => (mem_filter.mp (mem_product.mp h).1).2
  have qp : ∀ e ∈ S, 0 < q e :=
    fun _ h => Nat.sub_pos_of_lt (xm _ _ (good _ h) _ _)
  have cp : ∀ e ∈ S, ∀ f ∈ S, a e ≡ a f [MOD Nat.gcd (q e) (q f)] := by
    rintro ⟨⟨g,h⟩,i,k⟩ e ⟨⟨u,v⟩,l,w⟩ f
    have gh : g < h := good _ e
    have uv : u < v := good _ f
    dsimp only [a,q]
    rw [diff g h gh,diff u v uv]
    have ba := (Nat.sub_le (ordinate h) (ordinate g)).trans (bb h)
    have bc := (Nat.sub_le (ordinate v) (ordinate u)).trans (bb v)
    by_cases eq : (Y h k-Y g i)*(ordinate v-ordinate u) = (Y v w-Y u l)*(ordinate h-ordinate g)
    · obtain ⟨yg,y1,y2⟩ := ys g h gh i k
      obtain ⟨yr,y3,y4⟩ := ys u v uv l w
      have hsep := separate y1.le y2.le y3.le y4.le ba bc ps eq
      obtain ⟨rfl,rfl⟩ := distinct_secants g h gh u v uv (by
        simpa only [mul_comm] using hsep.symm)
      have eq' := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (bm gh)) eq
      unfold Y at eq' yg yr
      obtain ⟨rfl,rfl⟩ := jitter_unique g h gh i k l w (by omega)
      exact Nat.ModEq.refl _
    · let d := Nat.gcd (ordinate h-ordinate g + t*(Y h k-Y g i))
        (ordinate v-ordinate u + t*(Y v w-Y u l))
      have dt : d ∣ t := det_dvd eq ba bc ((Nat.sub_le _ _).trans (yb h k))
        ((Nat.sub_le _ _).trans (yb v w)) (ht.trans (lcmUpTo_eq _).symm)
      have dl : d ∣ ordinate h-ordinate g :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dt _)).mpr (Nat.gcd_dvd_left _ _)
      have dr : d ∣ ordinate v-ordinate u :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dt _)).mpr (Nat.gcd_dvd_right _ _)
      have shared (g h : Fin G) (gh : g < h) (i : Fin n)
          (dg : d ∣ ordinate h-ordinate g) : x g i ≡ ordinate last [MOD d] := by
        have le : ordinate g ≤ ordinate last := bm.monotone (last_le _)
        have l : ordinate last ≡ ordinate g [MOD d] :=
          (Nat.modEq_iff_dvd' le).mpr (dg.trans (divisible g h gh)) |>.symm
        have zt := (dvd_mul_of_dvd_left dt (Y g i)).modEq_zero_nat
        apply Nat.ModEq.trans _ l.symm
        simpa only [Nat.add_zero] using zt.add_left (ordinate g)
      exact (shared g h gh i dl).trans (shared u v uv l dr).symm
  obtain ⟨c,hc,hcb,div⟩ := translate S a q qp cp
  have card : S.card = e*n^2 := by simp [S,ed,pow_two]
  have cb : c ≤ z^(e*n^2) := by
    apply hcb.trans
    have le : (∏ e ∈ S, q e) ≤ ∏ _e ∈ S, z :=
      prod_le_prod' fun _ _ => (Nat.sub_le _ _).trans (xb _ _)
    simpa only [prod_const,card] using le
  · have zb : z ≤ z^(e*n^2) := Nat.le_self_pow (by positivity) _
    refine ⟨⟨fun g i => x g i+c,fun g i => ⟨Nat.add_pos_right _ hc,?_⟩,?_,?_,?_⟩⟩
    · rw [two_mul]; exact Nat.add_le_add ((xb _ _).trans zb) cb
    · intro g i k ik
      exact Nat.add_lt_add_right (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (jitter_mono g ik) _) tp) _) _
    · exact fun g h gh i k => Nat.add_lt_add_right (xm g h gh i k) _
    · intro g h gh i k
      dsimp only
      rw [Nat.add_sub_add_right]
      refine ⟨div ((g,h),i,k) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,gh⟩,mem_univ _⟩),?_⟩
      rw [diff g h gh i k]
      exact close ((Nat.sub_le _ _).trans ((bb h).trans bt)) (Nat.sub_pos_of_lt (pm gh))
        (ys g h gh i k).2.1.le (ys g h gh i k).2.2.le pl

private theorem choose_constants (B j r : ℕ) (hr : r = (B+5001)*(j+1)) :
    j < 2*r ∧ 2*B*j < 2*r ∧ 10000*(j+1) ≤ 2*r ∧ 4 ≤ r := by
  subst r
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The modulus and scale are chosen symbolically. Only the height of
the logarithm of the product needs an instance-specific calculation. -/
theorem make_array {G n B k j r y e H : ℕ}
    (position ordinate : Fin G → ℕ) (last : Fin G) (last_le : ∀ g, g ≤ last)
    (pm : StrictMono position) (bm : StrictMono ordinate)
    (pk : ∀ g, position g ≤ k) (bb : ∀ g, ordinate g ≤ B)
    (divisible : ∀ i h : Fin G, i < h → ordinate h - ordinate i ∣ ordinate last - ordinate i)
    (distinct_secants : ∀ i h : Fin G, i < h → ∀ j l : Fin G, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l)
    (np : 0 < n) (ep : 0 < e) (ed : (edges G).card = e)
    (hj : j = 2*G*n^2+1) (hr : r = (B+5001)*(j+1)) (hy : y = k*(2*r)+j)
    (small : 1 ≤ B ∧ B ≤ B*y+1)
    (height : G*n*(1+e*n^2*(2*(B*y+1)+Nat.clog 2 (y+1))) < 2^H) :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ ∃ x : ArrayData position n (2*Δ) L,
      (∏ z : Fin G × Fin n, x.site z.1 z.2) ≤ tower H := by
  let t := Nat.lcmUpto (B*y+1)
  have tp : 0 < t := Nat.lcmUpto_pos _
  have bt : B ≤ t := Nat.le_of_dvd tp
    (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr small))
  obtain ⟨p,q,s,lo⟩ := choose_constants B j r hr
  obtain ⟨x⟩ := translate_all position ordinate last last_le pm bm pk bb
    divisible distinct_secants np ep ed hj p q s hy bt rfl
  have limit : (∏ z : Fin G × Fin n, x.site z.1 z.2) < 2^(2^H:ℕ) :=
    outer_bound (s:=G*n) (e:=e*n^2) (h:=2*(B*y+1)+Nat.clog 2 (y+1))
      (z:=B+t*y) (D:=2*(B+t*y)^(e*n^2))
      (prod_bound (fun z => x.site z.1 z.2) (fun z => (x.bounds _ _).2)) le_rfl
      (base_bound (Y:=y) bt (Erdos287GapTheory.lcmUpto_le_four_pow _)) height
  refine ⟨t*r,2*(B+t*y)^(e*n^2),lo.trans (Nat.le_mul_of_pos_left _ tp),?_⟩
  rw [Nat.mul_left_comm 2 t r]
  exact ⟨x,limit.le⟩

end
end Erdos287.Scheme14FiveCRT
