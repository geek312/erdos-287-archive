import Divisors287.Popular

namespace Erdos287.Denominator
open Finset ClassicalDI ClassicalDI.Template145 ClassicalDI.Moments145
noncomputable section
set_option maxHeartbeats 1500000
attribute [local irreducible] ClassicalDI.sieveDimension M0

variable {L M n : ℕ} (G : Template145.GroupedTemplateConstruction L)

theorem parameter_bounds (hL : 0 < L) (M : ℕ) :
    (M : ℝ) / G.template.modulus ≤ G.sieveParameter M ∧
    G.sieveParameter M ≤ (Template145.groupTemplateDistanceScale L : ℝ) * M := by
  have hD : (1:ℝ) ≤ G.template.modulus := by exact_mod_cast G.template.modulus_pos
  have hS : (1:ℝ) ≤ Template145.groupTemplateDistanceScale L := by
    exact_mod_cast Template145.groupTemplateDistanceScale_pos hL
  exact ⟨div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg M) hS)
    (Nat.cast_nonneg _),div_le_self (by positivity) hD⟩

theorem form_size (hL : 0 < L) (hM : M0 ≤ M) (hn : n ∈ G.sieveInterval M)
    (i : Fin (145 * L)) :
    M < G.template.modulus * G.template.primeForm i n ∧
    (G.template.primeForm i n:ℝ) ≤ (40 * (Template145.groupTemplateDistanceScale L:ℝ)) * M := by
  let S := Template145.groupTemplateDistanceScale L
  have hS : (1:ℝ) ≤ S := by exact_mod_cast Template145.groupTemplateDistanceScale_pos hL
  have hm := Threshold.M0_pos.trans_le hM
  have hmp : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hsm := le_mul_of_one_le_left (Nat.cast_nonneg M : (0:ℝ) ≤ M) hS
  have hp : 0 < (S : ℝ) * M := by linarith
  have hw := G.sieveInterval_scaled_bounds hL hm hn
  have l := (lt_div_iff₀ hp).mp hw.1
  have u := (div_le_iff₀ hp).mp hw.2
  have lo : M < G.template.modulus * n := by
    have t : (M:ℝ) < G.template.modulus * (n:ℝ) := by linarith
    exact_mod_cast t
  have a : n ≤ G.template.primeForm i n :=
    (Nat.le_mul_of_pos_left _ (G.template.primeSlopes_pos i)).trans (Nat.le_succ _)
  have d : G.template.primeForm i n ≤ G.template.modulus * n + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.div_le_self _ _)) _
  have dr : (G.template.primeForm i n:ℝ) ≤ G.template.modulus * (n:ℝ) + 1 := by
    exact_mod_cast d
  exact ⟨lo.trans_le (Nat.mul_le_mul_left _ a),by change _ ≤ 40 * (S:ℝ) * M; linarith⟩

theorem interior {i j : Fin (145 * L)} (hij : i < j) (hL : 0 < L)
    (hM : M0 ≤ M) (hn : n ∈ G.sieveInterval M)
    (hu : (G.template.edgeDifference i j:ℝ) / Template145.groupTemplateDistanceScale L ≤
      (1060001/10000 : ℝ)) :
    (389970 / 1060001:ℝ) * M < G.template.edgeLeft i j n := by
  let S := Template145.groupTemplateDistanceScale L
  have hS : (0:ℝ) < S := by exact_mod_cast Template145.groupTemplateDistanceScale_pos hL
  have hm := Threshold.M0_pos.trans_le hM
  have hsm : 0 < (S:ℝ) * M := mul_pos hS (by exact_mod_cast hm)
  have g := (lt_div_iff₀ hsm).mp (G.sieveInterval_scaled_bounds hL hm hn).1
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hS).mp hu)
    (Nat.cast_nonneg (α:=ℝ) (G.template.edgeLeft i j n))
  rw [← Nat.cast_mul,G.template.edgeLeft_mul hij, Nat.cast_add,Nat.cast_mul] at ht
  apply lt_of_mul_lt_mul_left _ hS.le
  linarith only [g,ht,(Nat.cast_nonneg (α:=ℝ) (G.template.point i))]

theorem one_edge (hL : 0 < L) (hM : M0 ≤ M)
    (hheight : G.template.height ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1))
    (hn : n ∈ G.sieveInterval M) (i j : Fin (145 * L))
    (hg : good G.template (Template145.consecutiveGroups L) (i,j) n) :
    pairAt G.template.modulus M (G.template.point i / G.template.edgeDifference i j)
      (G.template.edgeLeft i j n) := by
  obtain ⟨hij,hp,hq,lo,hi⟩ := hg
  obtain ⟨l,u⟩ := G.good_group_edge_bounds hL i j hij lo hi
  obtain ⟨x,y⟩ := G.sieveInterval_scaled_bounds hL (Threshold.M0_pos.trans_le hM) hn
  have h := Template145.edgeLeft_window G.template hij n M _
    (by exact_mod_cast Template145.groupTemplateDistanceScale_pos hL)
    (Threshold.M0_ge_100000.trans hM) l u x.le y (G.point_div_scale_le hL hM hheight j)
  have hh := (coef G.template hij).2.2
  refine ⟨interior G hij hL hM hn u,h.2,_,_,hp,hq,
    G.template.edgeLeft_factorization hij n,?_,
    (form_size G hL hM hn i).1,(form_size G hL hM hn j).1,
    G.obstruction_bound hL hM hheight hn i,G.obstruction_bound hL hM hheight hn j⟩
  rw [G.template.edgeRight_factorization hij,hh]

theorem extract (hdim : 145 * L = ClassicalDI.sieveDimension) (hM : M0 ≤ M)
    (t : Finset ℕ) (ht : t ⊆ G.sieveInterval M)
    (hne : (useful t (primeGroupCount G.template (Template145.consecutiveGroups L))).Nonempty) :
    ∃ b Z, family G.template.modulus M b Z ∧ Z.Nonempty ∧
      (useful t (primeGroupCount G.template (Template145.consecutiveGroups L))).card ≤
          ClassicalDI.sieveDimension ^ 2 * Z.card := by
  have hL : 0 < L := by have := ClassicalDI.sieveDimension_pos; omega
  have hheight : G.template.height ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1) := by
    rw [← hdim]
    exact G.height_le_dyadic (by rw [hdim]; exact ClassicalDI.sieveDimension_ge_million)
  obtain ⟨⟨i,j⟩,U,hu,hsub,he,hcard⟩ :=
    popular _ hne (good G.template (Template145.consecutiveGroups L))
      (fun _ hn => local_pair _ _ (Template145.consecutiveGroups_monotone L) hn)
  obtain ⟨n,hn⟩ := hu
  have hij : i < j := (he n hn).1
  obtain ⟨hp,hb,_⟩ := coef G.template hij
  refine ⟨_,U.image (G.template.edgeLeft i j),⟨hp,hb,?_⟩,
    ⟨_,mem_image_of_mem _ hn⟩,?_⟩
  · intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact one_edge G hL hM hheight (ht (mem_filter.mp (hsub hm)).1) i j (he m hm)
  · rw [card_image_of_injective _ (edge_inj G.template hij)]
    simpa only [Fintype.card_prod,Fintype.card_fin,hdim,sq] using hcard

end
end Erdos287.Denominator
