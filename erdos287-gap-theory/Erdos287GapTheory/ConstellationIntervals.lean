import Erdos287GapTheory.FiniteReduction
import Erdos287GapTheory.GuidedConstellation

namespace Erdos287GapTheory.Constellation
open Finset

lemma scale_mul {u W h : ℕ} (hp : 0<h) (hd : h ∣ u) (hw : u ∣ W) :
    (u/h)*(W/u) = W/h := by
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = (W/u)*((u/h)*h) := by ring
    _ = _ := by rw [Nat.div_mul_cancel hd,Nat.div_mul_cancel hw,
      Nat.div_mul_cancel (hd.trans hw)]

def largeN (W : ℕ) := 20*(W+1)+B (3*W)+1

/-- A pair of hits removes the full closed real-endpoint interval from the
exceptional maxima, uniformly in the pair for this W. -/
theorem pair_excludes_interval {u v W N n : ℕ} (hW : 0<W) (hu : 0<u)
    (huv : u<v) (uw : u ∣ W) (vw : v ∣ W)
    (du : v-u ∣ u) (dv : v-u ∣ v)
    (hN : largeN W ≤ N) (hn : N≤n) (hn' : 5*n≤8*N)
    (hp : ((W/u)*n+1).Prime) (hq : ((W/v)*n+1).Prime) :
    ∀ M : ℕ, (33:ℝ)/20*(W/(v-u):ℕ)*N ≤ M →
      (M:ℝ) ≤ 27/10*(W/(v-u):ℕ)*N → M ∉ ExceptionalMaxima := by
  let h := v-u
  let s := W/h
  let a := u/h
  let b := v/h
  let p := (W/u)*n+1
  let q := (W/v)*n+1
  have hh : 0<h := by dsimp [h]; omega
  have hsw : s≤W := Nat.div_le_self _ _
  have hs : 0<s := Nat.div_pos (Nat.le_of_dvd hW (du.trans uw)) hh
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hu du) hh
  have hb : b≤W := (Nat.div_le_self _ _).trans (Nat.le_of_dvd hW vw)
  have hpn : n < p := by
    have := Nat.div_pos (Nat.le_of_dvd hW uw) hu
    dsimp [p]; nlinarith
  have hqn : n < q := by
    have := Nat.div_pos (Nat.le_of_dvd hW vw) (by omega : 0<v)
    dsimp [q]; nlinarith
  have hpa : a*p=s*n+a := by
    dsimp [a,p,s]; rw [Nat.mul_add,← Nat.mul_assoc,scale_mul hh du uw]; simp
  have hqb : b*q=s*n+b := by
    dsimp [b,q,s]; rw [Nat.mul_add,← Nat.mul_assoc,scale_mul hh dv vw]; simp
  have hid : b*q=a*p+1 := adjacent_identity uw vw huv du dv n
  have hbig : 20*(W+1)≤N := by unfold largeN at hN; omega
  have hB : B (3*W)<N := by unfold largeN at hN; omega
  intro M hlow hhigh
  change (33:ℝ)/20*s*N ≤ M at hlow
  change (M:ℝ) ≤ 27/10*s*N at hhigh
  have hlow' : 33*(s*N)≤20*M := by exact_mod_cast (show (33:ℝ)*(s*N)≤20*M by linarith)
  have hhigh' : 10*M≤27*(s*N) := by exact_mod_cast (show (10:ℝ)*M≤27*(s*N) by linarith)
  have hsN : N ≤ s*N := by nlinarith
  have hsn := Nat.mul_le_mul_left s hn
  have hsn' := Nat.mul_le_mul_left s hn'
  have hswN := Nat.mul_le_mul_right N hsw
  have hcut : M/(3*W+1)<N := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  apply exclude_of_cover
  refine ⟨3*W,a*p,p,q,a,b,hp,hq,lt_min (by omega) (by omega),?_,?_,rfl,hid.symm⟩
  · have hlog : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hbase : (M:ℝ)/Real.exp 1 ≤ (s:ℝ)*N := (div_le_iff₀ (Real.exp_pos _)).mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hlog.le) (show (0:ℝ) ≤ s*N by positivity)])
    have hnreal : (s:ℝ)*N ≤ s*n := by exact_mod_cast hsn
    have har : (1:ℝ) ≤ a := by exact_mod_cast ha
    change (M:ℝ)/Real.exp 1+1 ≤ ((a*p:ℕ):ℝ)
    rw [hpa]; push_cast; linarith
  · rw [← hid,hqb]
    nlinarith

/-- This is the pair input, before any assertion of an analytic estimate. -/
def pairAt (S : Finset ℕ) (W N : ℕ) : Prop :=
  ∃ n u v : ℕ, N≤n ∧ 5*n≤8*N ∧ u∈S ∧ v∈S ∧ u<v ∧
    ((W/u)*n+1).Prime ∧ ((W/v)*n+1).Prime

theorem bounded_gap_of_hits {q : ℕ → ℕ} (hq : ∀ m,100≤q m) {k W X : ℕ}
    (hW : 0<W) (hd : lcmSet (D q k) ∣ W) (hx : largeN W ≤ X)
    (hit : pairAt (D q k) W X) :
    ∃ Y : ℝ, (X:ℝ) ≤ Y ∧ (8/5:ℝ)*Y ≤ (3*W:ℕ)*X ∧
      ∀ M : ℕ, Y≤M → (M:ℝ)≤(8/5:ℝ)*Y → M ∉ ExceptionalMaxima := by
  obtain ⟨n,u,v,hn,hn',hu,hv,huv,hp,hq'⟩ := hit
  obtain ⟨du,dv⟩ := difference_divides q k u hu v hv huv
  have uw := (member_dvd hu).trans hd
  have vw := (member_dvd hv).trans hd
  let s := W/(v-u)
  have hs : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hW (du.trans uw)) (by omega)
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (s:ℝ)≤W := by exact_mod_cast (Nat.div_le_self W (v-u))
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg X (α:=ℝ))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg X (α:=ℝ))
  refine ⟨(33/20:ℝ)*s*X,by nlinarith,?_,?_⟩
  · push_cast; nlinarith
  · intro M hl hr
    apply pair_excludes_interval hW (positive hq k u hu) huv uw vw du dv hx hn hn' hp hq' M hl
    change (M:ℝ) ≤ 27/10*s*X
    nlinarith [show (0:ℝ) ≤ s*X by positivity]

def treeW (k : ℕ) (q : ℕ → ℕ) := (k+1).factorial * lcmSet (D q k)
theorem canonicalW_pos (k : ℕ) (q : ℕ → ℕ) (hq : ∀ m,100≤q m) :
    0 < treeW k q :=
  Nat.mul_pos (Nat.factorial_pos _) (lcm_pos (positive hq k))

theorem treeW_divisible (k : ℕ) (q : ℕ → ℕ) : lcmSet (D q k) ∣ treeW k q :=
  dvd_mul_left _ _

/-- A hit selects one entire difference layer that is free of exceptional
maxima. Each other layer is allowed its own proposed exceptional maximum. -/
theorem empty_layer_of_hit {q : ℕ → ℕ} (hq : ∀ m,100 ≤ q m)
    {U : ℕ → ℝ} {k W N : ℕ} (hW : 0<W) (hd : lcmSet (D q k) ∣ W)
    (hN : largeN W ≤ N) (hit : pairAt (D q k) W N)
    (layers : ∀ r < k, ∀ d ∈ D q r, U r ≤ d ∧ (d:ℝ) ≤ (51/50:ℝ)*U r) :
    ∃ r < k, ∀ M : ℕ, 2*(W:ℝ)*N ≤ M*U r → (M:ℝ)*U r ≤ (5/2:ℝ)*W*N →
      M ∉ ExceptionalMaxima := by
  obtain ⟨n,u,v,hn,hn',hu,hv,huv,hp,hq'⟩ := hit
  obtain ⟨du,dv⟩ := difference_divides q k u hu v hv huv
  obtain ⟨r,hr,hl⟩ := difference_layer q k u hu v hv huv
  have uw := (member_dvd hu).trans hd
  have vw := (member_dvd hv).trans hd
  have he := Nat.div_mul_cancel (du.trans uw)
  let h := v-u
  let s := W/h
  have he' : (s:ℝ)*h = W := by exact_mod_cast he
  have hh : (0:ℝ)<h := by exact_mod_cast (by dsimp [h]; omega : 0<h)
  obtain ⟨h₁,h₂⟩ := layers r hr _ hl
  change U r ≤ (h:ℝ) at h₁
  change (h:ℝ) ≤ 51/50*U r at h₂
  refine ⟨r,hr,?_⟩
  intro M hlow hhigh
  apply pair_excludes_interval hW (positive hq k u hu) huv uw vw du dv hN hn hn' hp hq' M
  · change (33:ℝ)/20*s*N ≤ M
    apply (mul_le_mul_iff_of_pos_right hh).mp
    have hm := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg M (α:=ℝ))
    have heN := congrArg (fun z : ℝ => z*(N:ℝ)) he'
    nlinarith [show (0:ℝ) ≤ W*N by positivity]
  · change (M:ℝ) ≤ 27/10*s*N
    apply (mul_le_mul_iff_of_pos_right hh).mp
    have hm := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg M (α:=ℝ))
    have heN := congrArg (fun z : ℝ => z*(N:ℝ)) he'
    nlinarith [show (0:ℝ) ≤ W*N by positivity]

end Erdos287GapTheory.Constellation
