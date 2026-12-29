import Erdos287.Scheme7EdgeOnlyConstellation
import Erdos287.Scheme7Jitter
import Erdos287.Scheme7Profiles

/-!
# A deterministic translation on joined edges

The profile depends only on G. Each cluster is an arithmetic progression.
Small determinants control compatibility of the translation, even when
the moduli have large common prime powers.
-/

namespace Erdos287.Scheme7
open Finset Scheme5

/-- An explicit bound, once a fixed group profile of height B has been chosen.
L is a positive integer with 1/L ≤ ε. -/
def siteBound (G m B L : ℕ) : ℕ :=
  let J := 2*G*m^2+1
  let P := (2*B+L+1)*(J+1)
  let Y := G*P+J
  let T := lcmUpTo (B*Y+1)
  let Z := B+T*Y
  Z+Z^((G*m)^2)

private theorem det_dvd {a b u v T : ℕ}
    (hne : u*b ≠ v*a) {B Y : ℕ} (ha : a ≤ B) (hb : b ≤ B)
    (hu : u ≤ Y) (hv : v ≤ Y) (hT : T = lcmUpTo (B*Y+1)) :
    Nat.gcd (a+T*u) (b+T*v) ∣ T := by
  let g := Nat.gcd (a+T*u) (b+T*v)
  have dl : g ∣ v*a+T*(u*v) := by
    rw [show v*a+T*(u*v) = v*(a+T*u) by ring]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have dr : g ∣ u*b+T*(u*v) := by
    rw [show u*b+T*(u*v) = u*(b+T*v) by ring]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have b₁ := Nat.mul_le_mul hu hb
  have b₂ := Nat.mul_le_mul hv ha
  rw [Nat.mul_comm Y B] at b₁ b₂
  change g ∣ T
  rw [hT]
  rcases lt_or_gt_of_ne hne with h | h
  · have d := Nat.dvd_sub dl dr
    rw [Nat.add_sub_add_right] at d
    exact d.trans (dvd_lcmUpTo (by omega) (by omega)).1
  · have d := Nat.dvd_sub dr dl
    rw [Nat.add_sub_add_right] at d
    exact d.trans (dvd_lcmUpTo (by omega) (by omega)).1

private theorem separate {u v a b p q P J B : ℕ}
    (hu : u ≤ p*P+J) (hu' : p*P ≤ u+J)
    (hv : v ≤ q*P+J) (hv' : q*P ≤ v+J)
    (ha : a ≤ B) (hb : b ≤ B) (hp : 2*B*J < P)
    (he : u*b = v*a) : p*b = q*a := by
  have ub := Nat.mul_le_mul_right b hu
  have ub' := Nat.mul_le_mul_right b hu'
  have va := Nat.mul_le_mul_right a hv
  have va' := Nat.mul_le_mul_right a hv'
  simp only [Nat.add_mul, show p*P*b = p*b*P by ring, show q*P*a = q*a*P by ring]
    at ub ub' va va'
  have h₁ := Nat.mul_le_mul_left J ha
  have h₂ := Nat.mul_le_mul_left J hb
  rw [Nat.mul_comm J B] at h₁ h₂
  rw [Nat.mul_assoc] at hp
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have := Nat.mul_le_mul_right P h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right P h
    rw [Nat.succ_mul] at this
    omega

private theorem translate {ι : Type} (E : Finset ι) (a q : ι → ℕ)
    (hq : ∀ z ∈ E, 0 < q z)
    (comp : ∀ i ∈ E, ∀ j ∈ E, a i ≡ a j [MOD Nat.gcd (q i) (q j)]) :
    ∃ c : ℕ, 0 < c ∧ c ≤ ∏ e ∈ E, q e ∧ ∀ z ∈ E, q z ∣ a z + c := by
  obtain ⟨r,hr⟩ := compatible_crt E a q hq comp
  let P := ∏ e ∈ E, q e
  have hp : 0 < P := Finset.prod_pos hq
  have lt := Nat.mod_lt r hp
  refine ⟨P - r%P, by omega, Nat.sub_le _ _, ?_⟩
  intro z hz
  have h : q z ∣ P := Finset.dvd_prod_of_mem q hz
  have he : a z ≡ r%P [MOD q z] := (hr z hz).symm.trans
    ((Nat.mod_modEq r P).symm.of_dvd h)
  apply Nat.modEq_zero_iff_dvd.mp
  exact (he.add_right _).trans (by rw [Nat.add_sub_of_le lt.le]; exact h.modEq_zero_nat)

private theorem offset_error {a u p T P J L : ℕ} {ε : ℝ} (he : 0 < ε)
    (hL : 1 ≤ ε*L) (ha : a ≤ T) (ht : 0 < T)
    (hu : u < p*P+J) (hu' : p*P < u+J) (hp : L*(J+1) ≤ P) :
    |((a+T*u : ℕ) : ℝ) - (p : ℝ) * ↑(T*P : ℕ)| < ε * ↑(T*P : ℕ) := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hu ht
  have h₂ := Nat.mul_lt_mul_of_pos_left hu' ht
  rw [Nat.mul_add, Nat.mul_left_comm T p] at h₁
  rw [Nat.mul_add, Nat.mul_left_comm T p] at h₂
  have hp' : (L : ℝ) * ((J : ℝ)+1) ≤ P := by exact_mod_cast hp
  have bd : (J : ℝ)+1 ≤ ε*P := by
    calc
      _ ≤ ε * L * ((J : ℝ)+1) := le_mul_of_one_le_left (by positivity) hL
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp' he.le
  have bd' : ((T*J+T : ℕ) : ℝ) ≤ ε * ↑(T*P : ℕ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ) T)]
  have hlow : p*(T*P) < a+T*u+(T*J+T) := by omega
  have hhigh : a+T*u < p*(T*P)+(T*J+T) := by omega
  have low : (p : ℝ)*↑(T*P : ℕ) < ↑(a+T*u : ℕ)+ (↑(T*J+T : ℕ) : ℝ) := by
    exact_mod_cast hlow
  have high : (↑(a+T*u : ℕ) : ℝ) < p*↑(T*P : ℕ)+(↑(T*J+T : ℕ) : ℝ) := by
    exact_mod_cast hhigh
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 3000000 in
/-- For every tolerance the height bound is uniform in the size m of the groups.
The common multiple uses only a product of the sites. -/
theorem exists_edge_only (G d m L : ℕ) {ε : ℝ} (he : 0 < ε) (hL : 1 ≤ ε*L) :
    ∃ (x : Fin G → Fin m → ℕ) (Δ U : ℕ),
      IsEdgeOnlyClusteredConstellation G d m x Δ ε ∧
      (∀ g i, x g i ≤ siteBound G m (profileHeight G) L) ∧
      0 < U ∧ U ≤ (siteBound G m (profileHeight G) L)^(G*m) ∧
      ∀ g i, x g i ∣ U*(d*Δ) := by
  classical
  obtain ⟨b,bb,bm,bd,sec⟩ := bounded_profiles G
  let B := profileHeight G
  let J := 2*G*m^2+1
  let P := (2*B+L+1)*(J+1)
  let Y := G*P+J
  let T := lcmUpTo (B*Y+1)
  let Z := B+T*Y
  have Jp : 0 < J := Nat.succ_pos _
  have Yp : 1 ≤ Y := by unfold Y; omega
  have Tpos : 0 < T := (dvd_lcmUpTo (j := 1) (by decide) (Nat.succ_pos _)).2
  have BT : B ≤ T := by
    refine le_trans ?_ (Nat.le_of_dvd Tpos
      (dvd_lcmUpTo (j := B*Y+1) (Nat.succ_pos _) le_rfl).1)
    have := Nat.mul_le_mul_left B Yp
    omega
  have pr : J < P := by
    have := Nat.mul_le_mul_right (J+1) (show 1 ≤ 2*B+L+1 by omega)
    dsimp only [P]
    omega
  have ps : 2*B*J < P := by
    unfold P
    nlinarith
  have pl : L*(J+1) ≤ P := Nat.mul_le_mul_right _ (by omega)
  let y (g : Fin G) (i : Fin m) := g.val*P+jitter g i
  let x (g : Fin G) (i : Fin m) := b g + T*y g i
  have yb (g : Fin G) (i : Fin m) : y g i ≤ Y :=
    Nat.add_le_add (Nat.mul_le_mul_right _ g.isLt.le) (by have := jitter_lt g i; unfold J; omega)
  have xb (g : Fin G) (i : Fin m) : x g i ≤ Z :=
    Nat.add_le_add (bb g) (Nat.mul_le_mul_left _ (yb g i))
  have zp : 0 < Z := by have := Nat.mul_pos Tpos Yp; unfold Z; omega
  have ys (g h : Fin G) (gh : g.val < h.val) (i j : Fin m) :
      y g i < y h j ∧
      y h j - y g i < (h.val-g.val)*P+J ∧
      (h.val-g.val)*P < (y h j - y g i)+J := by
    have a := Nat.mul_le_mul_right P gh
    rw [Nat.succ_mul] at a
    have ji := jitter_lt g i
    have jj := jitter_lt h j
    have ji' : jitter g i < J := by unfold J; omega
    have jj' : jitter h j < J := by unfold J; omega
    unfold y
    rw [Nat.sub_mul]
    omega
  have xm (g h : Fin G) (gh : g.val < h.val) (i j : Fin m) : x g i < x h j :=
    Nat.add_lt_add_of_lt_of_le (bm gh) (Nat.mul_le_mul_left T (ys g h gh i j).1.le)
  have diff (g h : Fin G) (gh : g.val < h.val) (i j : Fin m) :
      x h j - x g i = b h - b g + T*(y h j - y g i) := by
    have bg : b g < b h := bm gh
    have yt := Nat.mul_le_mul_left T (ys g h gh i j).1.le
    unfold x
    rw [Nat.mul_sub]
    omega
  let E := (univ : Finset ((Fin G × Fin m) × (Fin G × Fin m))).filter
    (fun e => e.1.1.val < e.2.1.val ∧ JoinedGroups G d e.1.1 e.2.1)
  let a (e : (Fin G × Fin m) × (Fin G × Fin m)) := x e.1.1 e.1.2
  let q (e : (Fin G × Fin m) × (Fin G × Fin m)) := x e.2.1 e.2.2 - a e
  have qp : ∀ e ∈ E, 0 < q e := by
    intro e h
    exact Nat.sub_pos_of_lt (xm _ _ (mem_filter.mp h).2.1 _ _)
  have cp : ∀ e ∈ E, ∀ f ∈ E, a e ≡ a f [MOD Nat.gcd (q e) (q f)] := by
    rintro ⟨⟨g,i⟩,h,j⟩ e ⟨⟨r,u⟩,s,v⟩ f
    have gh : g.val < h.val := (mem_filter.mp e).2.1
    have rs : r.val < s.val := (mem_filter.mp f).2.1
    dsimp only [a,q]
    rw [diff g h gh, diff r s rs]
    have ba : b h - b g ≤ B := (Nat.sub_le _ _).trans (bb h)
    have bb' : b s - b r ≤ B := (Nat.sub_le _ _).trans (bb s)
    by_cases eq : (y h j-y g i)*(b s-b r) = (y s v-y r u)*(b h-b g)
    · obtain ⟨yg,y1,y2⟩ := ys g h gh i j
      obtain ⟨yr,y3,y4⟩ := ys r s rs u v
      obtain ⟨rfl,rfl⟩ := sec g h r s gh rs
        (separate y1.le y2.le y3.le y4.le ba bb' ps eq)
      have eq' := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (show b g < b h from bm gh)) eq
      unfold y at eq' yg yr
      obtain ⟨rfl,rfl⟩ := jitter_unique g h gh i j u v (by omega)
      exact Nat.ModEq.refl _
    · let z := Nat.gcd (b h-b g + T*(y h j-y g i)) (b s-b r + T*(y s v-y r u))
      have zt : z ∣ T := det_dvd eq ba bb' ((Nat.sub_le _ _).trans (yb h j))
        ((Nat.sub_le _ _).trans (yb s v)) rfl
      have l : z ∣ b h-b g :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left zt _)).mpr (Nat.gcd_dvd_left _ _)
      have rr : z ∣ b s-b r :=
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left zt _)).mpr (Nat.gcd_dvd_right _ _)
      have l' : z ∣ x g i := dvd_add (l.trans (bd g h gh)) (dvd_mul_of_dvd_left zt _)
      have r' : z ∣ x r u := dvd_add (rr.trans (bd r s rs)) (dvd_mul_of_dvd_left zt _)
      exact l'.modEq_zero_nat.trans r'.modEq_zero_nat.symm
  obtain ⟨c,hc,hcb,edges⟩ := translate E a q qp cp
  have cb : c ≤ Z^((G*m)^2) := by
    apply hcb.trans
    calc
      _ ≤ ∏ _e ∈ E, Z := Finset.prod_le_prod' fun e _ =>
        (Nat.sub_le _ _).trans (xb _ _)
      _ = Z^E.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right zp (by
        have := Finset.card_le_univ E
        simpa [sq] using this)
  let site (g : Fin G) (i : Fin m) := x g i+c
  have sp (g : Fin G) (i : Fin m) : 0 < site g i := Nat.add_pos_right _ hc
  have sb (g : Fin G) (i : Fin m) : site g i ≤ siteBound G m B L := Nat.add_le_add (xb g i) cb
  let U := ∏ z : Fin G × Fin m, site z.1 z.2
  refine ⟨site,T*P,U,⟨he,Nat.mul_pos Tpos (by omega),sp,?_,?_,?_⟩,sb,
    Finset.prod_pos (fun _ _ => sp _ _),?_,?_⟩
  · intro g i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (jitter_mono g hij) _) Tpos) _) _
  · intro g h gh i j
    exact Nat.add_lt_add_right (xm g h gh i j) _
  · intro g h gh hg i j
    unfold site
    rw [Nat.add_sub_add_right]
    refine ⟨edges ((g,i),h,j) (mem_filter.mpr ⟨mem_univ _,gh,hg⟩),?_⟩
    rw [diff g h gh i j]
    exact offset_error he hL ((Nat.sub_le _ _).trans ((bb h).trans BT)) Tpos
      (ys g h gh i j).2.1 (ys g h gh i j).2.2 pl
  · have prod : U ≤ ∏ _z : Fin G × Fin m, siteBound G m B L :=
      Finset.prod_le_prod' (fun z _ => sb _ _)
    simpa [B] using prod
  · intro g i
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem
      (fun z : Fin G × Fin m => site z.1 z.2) (mem_univ (g,i))) _

theorem exists_eleven_array (m : ℕ) :
    ∃ F : ElevenArray m, F.U ≤ siteBound 11 m (profileHeight 11) 1000 ^ (11*m) := by
  obtain ⟨x,Δ,U,geo,_,up,ub,dvd⟩ := exists_edge_only 11 3 m 1000
    (ε := 1/1000) (by norm_num) (by norm_num)
  exact ⟨⟨x,Δ,U,geo,up,dvd⟩,ub⟩

end Erdos287.Scheme7
