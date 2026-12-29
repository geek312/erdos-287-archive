import Erdos287.Scheme19CartesianBoxes
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {X j i J : ℕ} {b v : Tuple}

def restrictTuple (G : Finset (Fin 8)) (v : Tuple) : Tuple := fun k => if k ∈ G then v k else 1

def side (X j : ℕ) (b : Tuple) (G : Finset (Fin 8)) :=
  (cartesian X j b).image (restrictTuple G)

def splice (G : Finset (Fin 8)) (u v : Tuple) : Tuple := fun k => if k ∈ G then u k else v k

theorem splice_complete (G : Finset (Fin 8)) {u v : Tuple}
    (hu : u ∈ side X j b G) (hv : v ∈ side X j b Gᶜ) :
    splice G u v ∈ cartesian X j b ∧
    restrictTuple G (splice G u v) = u ∧ restrictTuple Gᶜ (splice G u v) = v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have e : splice G (restrictTuple G x) (restrictTuple Gᶜ y) = splice G x y := by
    funext k; by_cases kG : k ∈ G <;> simp [splice,restrictTuple,kG]
  rw [e]
  refine ⟨Fintype.mem_piFinset.mpr ?_,?_,?_⟩
  · intro k
    unfold splice
    split
    · exact Fintype.mem_piFinset.mp hx k
    · exact Fintype.mem_piFinset.mp hy k
  all_goals funext k;by_cases kG : k ∈ G <;> simp [splice,restrictTuple,kG]

theorem cartesian_sum (G : Finset (Fin 8)) {R : Type*} [AddCommMonoid R]
    (F : Tuple → R) (X j : ℕ) (b : Tuple) :
    ∑ v ∈ cartesian X j b, F v =
      ∑ u ∈ side X j b G, ∑ v ∈ side X j b Gᶜ, F (splice G u v) := by
  rw [←sum_product (f:=fun z : Tuple × Tuple => F (splice G z.1 z.2))]
  refine sum_bij (fun v _ => (restrictTuple G v,restrictTuple Gᶜ v))
    (fun _ hv => mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩) ?_ ?_ ?_
  · intro u _ v _ eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    funext k
    by_cases hk : k ∈ G
    · simpa only [restrictTuple,hk,if_true] using congrFun e k
    · simpa [restrictTuple,hk] using congrFun f k
  · rintro ⟨u,v⟩ h
    obtain ⟨m,a,c⟩ := splice_complete G (mem_product.mp h).1 (mem_product.mp h).2
    exact ⟨_,m,Prod.ext a c⟩
  · intro v _
    congr 1
    funext k
    by_cases hk : k ∈ G <;> simp [splice,restrictTuple,hk]

theorem splice_product (G : Finset (Fin 8)) (u v : Tuple)
    {R : Type*} [CommMonoid R] (w : Fin 8 → ℕ → R) :
    (∏ i, w i (splice G u v i)) = (∏ i ∈ G, w i (u i)) * ∏ i ∈ Gᶜ, w i (v i) := by
  rw [←prod_mul_prod_compl G]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [splice,if_pos hk]
  · exact prod_congr rfl fun k hk => by rw [splice,if_neg (mem_compl.mp hk)]

theorem cartesian_fiber (jp : 1 ≤ meshCut X j) (hb : b ∈ strictInteriorBoxes X j)
    {i : ℕ} (hi : i ∈ interior X j) :
    ∑ v ∈ cartesian X j b with (∏ k, v k)-1 = i, Scheme18Witness.weight X v = boxMass X j i b := by
  let T := (cartesian X j b).filter (fun v => (∏ k, v k)-1 = i)
  have eq : T.filter (fun v => Scheme18Witness.weight X v ≠ 0) =
      (live X i).filter (fun v => Scheme18Witness.key (meshCut X j) v = b) := by
    ext v
    constructor
    · intro h
      obtain ⟨hv,m⟩ := mem_filter.mp h
      obtain ⟨hc,e⟩ := mem_filter.mp hv
      have p := (cartesian_product_interior jp hb hc).1
      have f := tuple_factorization v (fun k => (cartesian_slice hc k).1)
      have n : (∏ k, v k) = i+1 := by omega
      rw [n] at f
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨f,m⟩,cartesian_key hc⟩
    · intro h
      obtain ⟨hv,e⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨cartesian_of_live hi hv e,?_⟩,(mem_filter.mp hv).2⟩
      rw [fact_product (mem_filter.mp hv).1,Nat.add_sub_cancel]
  rw [boxMass,←eq]
  conv_rhs => rw [sum_filter]
  exact sum_congr rfl fun v _ => by by_cases h : Scheme18Witness.weight X v = 0 <;> simp [h]

theorem cartesian_mass (jp : 1 ≤ meshCut X j) (hb : b ∈ strictInteriorBoxes X j)
    (A : ℕ → ℝ) :
    ∑ v ∈ cartesian X j b, A (∏ k, v k) * Scheme18Witness.weight X v =
      ∑ i ∈ interior X j, A (i+1) * boxMass X j i b := by
  have hh (v : Tuple) (hv : v ∈ cartesian X j b) := (cartesian_product_interior jp hb hv).2
  rw [←sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro i hi
  rw [←cartesian_fiber jp hb hi,mul_sum]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hc,e⟩ := mem_filter.mp hv
  have p := (cartesian_product_interior jp hb hc).1
  rw [show (∏ k, v k) = i+1 by omega]

end
end Erdos287.Scheme19Rect
