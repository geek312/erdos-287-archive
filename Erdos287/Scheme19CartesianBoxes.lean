import Erdos287.Scheme18WitnessFinal
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000


variable {X j i J : ℕ} {b v : Tuple}

theorem tuple_factorization {m : ℕ} (v : Fin m → ℕ) (hp : ∀ k, 0 < v k) :
    v ∈ factorizations m (∏ k, v k) := by
  induction m with
  | zero =>
    have e : v = fun _ => 1 := by funext i;exact Fin.elim0 i
    simp [factorizations,e]
  | succ m ih =>
    have pos := prod_pos (s:=univ) (f:=v) (fun i _ => hp i)
    rw [Fin.prod_univ_succ,factorizations]
    refine mem_biUnion.mpr ⟨(v 0,∏ i : Fin m, v i.succ), Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl,?_⟩,mem_image.mpr ⟨Fin.tail v,ih _ (fun i => hp i.succ),?_⟩⟩
    · rw [←Fin.prod_univ_succ];exact pos.ne'
    · exact Fin.cons_self_tail _

def corner (J : ℕ) (b : Tuple) := ∏ i, endpoint J b i

def roughCoord (X n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → roughCut X < p

def boxSlice (X J : ℕ) (b : Tuple) (k : Fin 8) : Finset ℕ :=
  (Icc 1 X).filter fun n => ⌊log n/log (ratio J)⌋₊ = b k ∧ roughCoord X n

def cartesian (X j : ℕ) (b : Tuple) : Finset Tuple :=
  Fintype.piFinset (boxSlice X (meshCut X j) b)

def core (X J : ℕ) (b : Tuple) := (X:ℝ)/J < corner J b ∧
    corner J b * ratio J ^ 16 < X

def strictInteriorBoxes (X j : ℕ) :=
  (boxes X j).filter (core X (meshCut X j))

theorem cartesian_key (h : v ∈ cartesian X j b) :
    key (meshCut X j) v = b := by
  funext i
  exact (mem_filter.mp (Fintype.mem_piFinset.mp h i)).2.1

theorem cartesian_slice (h : v ∈ cartesian X j b) (i : Fin 8) :
    0 < v i ∧ v i ≤ X ∧ roughCoord X (v i) :=
  let r := mem_filter.mp (Fintype.mem_piFinset.mp h i)
  ⟨(mem_Icc.mp r.1).1,(mem_Icc.mp r.1).2,r.2.2⟩

theorem cartesian_of_live (hi : i ∈ interior X j) (hv : v ∈ live X i)
    (hb : key (meshCut X j) v = b) : v ∈ cartesian X j b := by
  refine Fintype.mem_piFinset.mpr fun k => mem_filter.mpr ⟨mem_Icc.mpr
    ⟨factor_pos hv k,?_⟩,congrFun hb k,rough_factors hi hv k⟩
  apply le_trans _ (show i+1 ≤ X from mem_range.mp (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have e : v k ∣ i+1 := (fact_product (mem_filter.mp hv).1) ▸ dvd_prod_of_mem v (mem_univ k)
  exact Nat.le_of_dvd (by omega) e

theorem corner_bounds (jp : 1 ≤ J) (vp : ∀ k, 0 < v k) (hk : key J v = b) :
    corner J b ≤ ((∏ k, v k : ℕ):ℝ) ∧ ((∏ k, v k : ℕ):ℝ) < corner J b * ratio J^8 := by
  subst b
  rw [Nat.cast_prod]
  have pos := zero_lt_one.trans (ratio_pos jp)
  refine ⟨prod_le_prod (fun i _ => by unfold endpoint; positivity)
    (fun i _ => (box_interval jp (vp i)).1),?_⟩
  have r := prod_lt_prod_of_nonempty (s:=univ) (f:=fun k => (v k:ℝ))
    (g:=fun k => endpoint J (key J v) k * ratio J)
    (fun k _ => Nat.cast_pos.mpr (vp k)) (fun k _ => (box_interval jp (vp k)).2) univ_nonempty
  simpa [prod_mul_distrib,corner] using r

theorem cartesian_product_interior (jp : 1 ≤ meshCut X j) (hb : b ∈ strictInteriorBoxes X j)
    (hv : v ∈ cartesian X j b) :
    0 < (∏ k, v k) ∧ (∏ k, v k)-1 ∈ interior X j := by
  let J := meshCut X j
  let n := ∏ k, v k
  have vp := fun k => (cartesian_slice hv k).1
  have np : 0 < n := prod_pos fun k _ => vp k
  have e : n-1+1=n := by omega
  have rough : roughCoord X n := by
    intro p hp hd
    obtain ⟨k,_,q⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff v).mp hd
    exact (cartesian_slice hv k).2.2 p hp q
  obtain ⟨l,u⟩ := (mem_filter.mp hb).2
  obtain ⟨ll,uu⟩ := corner_bounds jp vp (cartesian_key hv)
  have lo : X/J < n := by
    apply (Nat.div_lt_iff_lt_mul jp).mpr
    exact_mod_cast (div_lt_iff₀ (show (0:ℝ) < J by positivity)).mp (l.trans_le ll)
  have pos := ratio_pos jp
  have top : (n:ℝ)*ratio J^8 < X := by
    apply lt_trans (mul_lt_mul_of_pos_right uu (pow_pos (zero_lt_one.trans pos) 8))
    rw [mul_assoc,←pow_add]
    exact u
  have xx : (n:ℝ) < X :=
    lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pos.le)) top
  have hr : n-1 ∈ range X := by have := Nat.cast_lt.mp xx;exact mem_range.mpr (by omega)
  refine ⟨np,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,?_⟩,?_⟩⟩
  · intro h
    change n-1 ∈ cutSites X (roughCut X) J at h
    have hu := (mem_filter.mp h).2
    rw [e] at hu
    rcases hu with h|h|h
    · obtain ⟨⟨p,c⟩,r,eq⟩ := mem_image.mp h
      obtain ⟨a,d⟩ := mem_product.mp r
      obtain ⟨xx,hp⟩ := mem_filter.mp a
      have dv : p ∣ n := eq ▸ dvd_pow_self p (ne_of_gt (mem_Icc.mp d).1)
      exact (rough p hp dv).not_ge (mem_Icc.mp xx).2
    · exact lo.not_ge h
    · exact top.not_ge h
  · change roughCoord X (n-1+1)
    rwa [e]

end
end Erdos287.Scheme19Rect
