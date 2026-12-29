import Erdos287PrimeTheory.ArityEnvelope
import Erdos287PrimeTheory.ArityScale
import Erdos287GapTheory.LogTargets

namespace Erdos287PrimeTheory
open Erdos287GapTheory Erdos287GapTheory.Constellation Real Filter

/-- The two omitted multiples cut out an arity layer even though different
exceptional arities could have unrelated maximum denominators. -/
theorem arity_empty_layer {q : ℕ → ℕ} (hq : ∀ j, 100≤q j) {d W N : ℕ}
    {U : ℕ → ℝ} (hW : 0<W) (hd : lcmSet (D q d) ∣ W) (hN : largeN W≤N)
    (hit : pairAt (D q d) W N)
    (layers : ∀ r < d, ∀ a ∈ D q r, U r ≤ a ∧ (a:ℝ)≤51/50*U r) :
    ∃ r < d, ∀ k ∈ ExceptionalLengths,
      ¬((11/10:ℝ)*W*N ≤ k*U r ∧ (k:ℝ)*U r ≤ (111/100:ℝ)*W*N) := by
  obtain ⟨n,u,v,hn,hn',hu,hv,huv,hp,hp'⟩ := hit
  obtain ⟨du,dv⟩ := difference_divides q d u hu v hv huv
  obtain ⟨r,hr,hm⟩ := difference_layer q d u hu v hv huv
  let h := v-u
  let s := W/h
  have huW := (member_dvd hu).trans hd
  have hvW := (member_dvd hv).trans hd
  have he : (s:ℝ)*h = W := by exact_mod_cast Nat.div_mul_cancel (du.trans huW)
  have hh : (0:ℝ)<h := by exact_mod_cast (show 0<h by dsimp [h]; omega)
  obtain ⟨low,high⟩ := layers r hr _ hm
  change U r≤(h:ℝ) at low
  change (h:ℝ)≤51/50*U r at high
  have hu0 : 0<U r := by linarith
  have heN : (s:ℝ)*N*h = W*N := by rw [mul_right_comm,he]
  refine ⟨r,hr,?_⟩
  rintro k ⟨M,exc⟩ ⟨kl,ku⟩
  obtain ⟨ml,mu⟩ := exceptional_arity_envelope exc
  apply pair_excludes_interval hW (positive hq d u hu) huv huW hvW du dv hN hn hn' hp hp' M _ _ ⟨k,exc⟩
  · change (33:ℝ)/20*s*N ≤ M
    apply (mul_le_mul_iff_of_pos_right hh).mp
    have mm := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg M (α:=ℝ))
    have kk := mul_lt_mul_of_pos_right ml hu0
    nlinarith only [mm,kk,kl,heN,show 0≤(W:ℝ)*N by positivity]
  · change (M:ℝ) ≤ 27/10*s*N
    apply (mul_le_mul_iff_of_pos_right hh).mp
    have mm := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg M (α:=ℝ))
    have kk := mul_lt_mul_of_pos_right mu hu0
    nlinarith only [mm,kk,ku,heN,show 0≤(W:ℝ)*N by positivity]

/-- Uniform control of a tree chosen *after* a dense set of arity
logarithms has supplied the offsets. -/
private theorem tree_scale_bound (d : ℕ) (q : ℕ → ℕ) (hq : ∀ j, 100≤q j)
    {z t : ℝ} (_ht : 0≤t) (hz : z≤3*(d.factorial:ℝ)*t)
    (layer : ∀ a ∈ D q d, (a:ℝ)≤51/50*exp z) :
    (treeW d q:ℝ) ≤ ((d+1).factorial:ℝ)*(51/50)^(d+1) *
      exp ((3*(d+1)*(d.factorial:ℝ))*t) := by
  have L := lcm_bound (positive hq d) layer
  rw [card_D hq] at L
  unfold treeW
  push_cast
  calc
    _ ≤ ((d+1).factorial:ℝ)*(51/50*exp z)^(d+1) := by gcongr
    _ = ((d+1).factorial:ℝ)*(51/50)^(d+1)*exp (((d+1:ℕ):ℝ)*z) := by
      rw [mul_pow,exp_nat_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hz (show 0≤(d:ℝ)+1 by positivity)]

theorem arity_log_holes_of_supply (d : ℕ) (supply : ConstellationSupply d) :
    ∃ c > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ v₀ : ℝ, ∀ l H : ℝ, v₀≤l → H₀≤H → H≤log l →
      ∃ x : ℝ, l≤x ∧ x+c*H≤l+H ∧ ∀ k : ℕ, k∈ExceptionalLengths →
        ¬(x≤log k ∧ log k≤x+c*H) := by
  obtain ⟨N₀,supply⟩ := supply
  let F : ℝ := d.factorial
  let A : ℝ := 3*((d:ℝ)+1)*F
  let B : ℝ := ((d+1).factorial:ℝ)*(51/50)^(d+1)
  let c : ℝ := 1/(10*(A+1))
  let m := log 100+(d:ℝ)*log (51/50)
  have fpos : 0<F := by dsimp [F]; exact_mod_cast Nat.factorial_pos d
  have apos : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have ident : c*(10*(A+1))=1 := by dsimp [c]; field_simp
  have fa : 3*F ≤ A := by dsimp [A]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) fpos.le]
  have m0 : 0 ≤ m := add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  refine ⟨c,cp,(2*m+1)/c,by positivity,max (1000+2*(N₀:ℝ)) ((100*B)^2),?_⟩
  intro l H hl hH hlog
  have ll := (le_max_left _ _).trans hl
  have lpos : 0<l := by linarith [Nat.cast_nonneg (α:=ℝ) N₀]
  let t := c*H
  have margin := (div_le_iff₀ cp).mp hH
  have tpos : 0<t := by dsimp [t]; nlinarith
  have rwt : 10*(A+1)*t=H := by dsimp [t]; linear_combination H*ident
  have tH : t+3*F*t ≤ H := by nlinarith only [rwt,mul_le_mul_of_nonneg_right fa tpos.le,mul_nonneg apos.le tpos.le,tpos.le]
  let S : Set ℝ := {y | ∃ k : ℕ, k ∈ ExceptionalLengths ∧ log k=y}
  by_contra! bad
  have dense (x : ℝ) (xl : l≤x) (xu : x+t≤l+H) : ∃ y ∈ S, x≤y ∧ y≤x+t := by
    obtain ⟨k,hk,k1,k2⟩ := bad x xl xu
    exact ⟨log k,⟨k,hk,rfl⟩,k1,k2⟩
  obtain ⟨v,hv,vl,vu⟩ := dense (l+H-t) (by linarith [mul_nonneg fpos.le tpos.le]) (by linarith)
  have lv : l ≤ v := by linarith [mul_nonneg fpos.le tpos.le]
  have em := log_embedding (k:=d) tpos hv (by change l+3*F*t≤v; linarith)
    (fun x xl xu => dense x xl (xu.trans (by linarith))) (by change m ≤ t/2; dsimp [t]; nlinarith)
  obtain ⟨z,q,hq,layer⟩ := em
  let W := treeW d q
  have bound : (W:ℝ) ≤ B*exp (A*t) :=
    tree_scale_bound d q hq tpos.le (by linarith only [(layer d le_rfl).2.1,tpos.le] :
      z d ≤3*(d.factorial:ℝ)*t) (fun a ha => ((layer d le_rfl).2.2 a ha).2)
  have e : exp (A*t) ≤ sqrt l := by
    rw [sqrt_eq_rpow,Real.rpow_def_of_pos lpos]
    apply exp_le_exp.mpr
    nlinarith only [rwt,hlog,tpos.le,mul_nonneg apos.le tpos.le]
  have sr := Real.sq_sqrt lpos.le
  have br : 100*B ≤ sqrt l := by
    nlinarith only [(le_max_right _ _).trans hl,sr,Real.sqrt_nonneg l,bp]
  have small : (W:ℝ) ≤ v/100 := by
    have := bound.trans (mul_le_mul_of_nonneg_left e bp.le)
    nlinarith only [this,mul_le_mul_of_nonneg_right br (Real.sqrt_nonneg l),sr,lv]
  let N := ⌊exp v/((11/10:ℝ)*W)⌋₊
  obtain ⟨n₀,nlarge,wlog,base,top⟩ := arity_scale (N₀:=N₀) (canonicalW_pos d q hq) small (ll.trans lv)
  have hit := supply N n₀ q hq wlog
  obtain ⟨r,rd,excluded⟩ := arity_empty_layer (W:=W) (U:=fun i => exp (z i)) hq
    (canonicalW_pos d q hq) (treeW_divisible d q) nlarge hit (fun r hr => (layer r hr.le).2.2)
  obtain ⟨k,hk,ke⟩ := (layer r rd.le).1
  have kp : (0:ℝ)<k := by
    obtain ⟨M,hM⟩ := hk
    exact_mod_cast (show 0<k by have := (exceptional_arity_cutoffs hM).1; omega)
  have eq : (k:ℝ)*exp (z r) = exp v := by rw [←exp_log kp,←exp_add,ke]; congr 1; ring
  exact excluded k hk ⟨eq.symm ▸ base,eq.symm ▸ top⟩

end Erdos287PrimeTheory
