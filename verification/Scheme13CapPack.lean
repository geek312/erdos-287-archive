import verification.Scheme13RosserScore

/-! Spend a fixed number of individual decisions at the start of a
Rosser string. Once all remaining primes are small, a single contiguous
cut fits into the two residual capacities. -/
namespace Erdos287.Scheme13CapPack
open Finset Chen.LinearSieve Scheme10Far Scheme13RosserScore
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {P : Finset ℕ} {p z j : ℕ} {u : Bool} {R S D w : ℝ} {xs ys ps : List ℕ}

def putL (p : ℕ) (v : List ℕ × List ℕ) := (p :: v.1,v.2)
def putR (p : ℕ) (v : List ℕ × List ℕ) := (v.1,p :: v.2)

def contiguous (C : ℝ) : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | p :: qs => if (p:ℝ) ≤ C then putL p (contiguous (C/p) qs) else ([],p :: qs)

def assign : ℕ → ℝ → List ℕ → List ℕ × List ℕ
  | 0, C, qs => contiguous C qs
  | _+1, _, [] => ([],[])
  | m+1, C, p :: qs =>
    if (p:ℝ) ≤ C then putL p (assign m (C/p) qs) else putR p (assign m C qs)

def next (ys : List ℕ) := ys.headD 1

def Stops (R : ℝ) (xs ys : List ℕ) :=
  ys ≠ [] → R < (xs.prod:ℝ) * next ys

theorem next_mem (h : ys ≠ []) : next ys ∈ ys := by
  cases ys with
  | nil => contradiction
  | cons p qs => exact List.mem_cons_self

theorem head_bound (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z (p::ps)) :
    (1:ℝ) ≤ p ∧ 1 ≤ (ps.prod:ℝ) := by
  obtain ⟨hp,_,a⟩ := chain_cons.mp h
  have t : 0 < ps.prod := by exact_mod_cast a.positive hP
  exact ⟨by exact_mod_cast (hP p hp).one_lt.le,by exact_mod_cast t⟩

theorem contiguous_eq (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps)
    (hr : 1 ≤ R) :
    contiguous R ps = (xs,ys) ↔ ps = xs ++ ys ∧ (xs.prod:ℝ) ≤ R ∧ Stops R xs ys := by
  induction ps generalizing R xs ys z with
  | nil =>
    cases xs <;> cases ys <;> simp [contiguous,Stops,hr]
  | cons p ps ih =>
    have one := head_bound hP h
    have pos : 0 < (p:ℝ) := by linarith [one.1]
    have tail := (chain_cons.mp h).2.2
    rw [contiguous]
    split_ifs with le
    · have hr' := (one_le_div pos).mpr le
      cases xs with
      | nil =>
        simp only [putL,Prod.mk.injEq,List.cons_ne_nil,false_and,List.nil_append,
          false_iff,not_and]
        rintro rfl _ hh
        have b := hh (by simp)
        simp [next] at b
        linarith
      | cons q qs =>
        simp only [putL,Prod.mk.injEq,List.cons.injEq,List.cons_append]
        by_cases e : p = q
        · subst q
          simp only [true_and]
          rw [← Prod.ext_iff (x := contiguous (R/p) ps) (y := (qs,ys)),ih tail hr']
          rw [List.prod_cons,Nat.cast_mul,mul_comm (p:ℝ),← le_div_iff₀ pos]
          simp only [Stops,List.prod_cons,Nat.cast_mul,div_lt_iff₀ pos,mul_assoc,mul_comm]
        · simp [e]
    · have lt := lt_of_not_ge le
      cases xs with
      | nil =>
        simp only [Prod.mk.injEq,true_and,List.nil_append]
        exact ⟨fun eq => ⟨eq,by simpa using hr,by subst ys; simp [Stops,next,lt]⟩,And.left⟩
      | cons q qs =>
        simp only [Prod.mk.injEq,show ([] : List ℕ) ≠ q::qs from by simp,false_and,false_iff,not_and]
        rintro eq b _
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have a := tail.sub (List.sublist_append_left qs ys)
        have hq : 0 < qs.prod := by exact_mod_cast a.positive hP
        have ht : (1:ℝ) ≤ qs.prod := by exact_mod_cast hq
        rw [List.prod_cons,Nat.cast_mul] at b
        exact lt.not_ge ((le_mul_of_one_le_right pos.le ht).trans b)

theorem contiguous_fits (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps)
    (hr : 1 ≤ R) (hs : 1 ≤ S) (hb : (ps.prod:ℝ)*w ≤ R*S)
    (hw : ∀ p ∈ ps, (p:ℝ) ≤ w) (e : contiguous R ps = (xs,ys)) :
    (xs.prod:ℝ) ≤ R ∧ (ys.prod:ℝ) ≤ S := by
  obtain ⟨rfl,hx,ht⟩ := (contiguous_eq hP h hr).mp e
  refine ⟨hx,?_⟩
  by_cases hy : ys = []
  · simpa [hy] using hs
  have ha := hw _ (List.mem_append.mpr (Or.inr (next_mem hy)))
  have hxp := (h.sub (List.sublist_append_left xs ys)).positive hP
  have a := (ht hy).trans_le (mul_le_mul_of_nonneg_left ha hxp.le)
  rw [List.prod_append,Nat.cast_mul,mul_right_comm] at hb
  have b := (mul_le_mul_of_nonneg_right a.le (Nat.cast_nonneg ys.prod)).trans hb
  exact le_of_mul_le_mul_left b (by linarith : 0 < R)

theorem valid_member (e : ps ∈ rosserTerms P z u D) :
    Chain P z ps :=
  ⟨mem_rosserTerms_factors _ _ _ _ e,mem_rosserTerms_pairwise _ _ _ _ e⟩

theorem square_room (hP : ∀ p ∈ P, Nat.Prime p)
    (e : p :: ps ∈ rosserTerms P z u D) :
    (p:ℝ)^2 < D ∧ 1 < D/p := by
  obtain ⟨a,b,c,d⟩ := rosser_cons.mp e
  have hp : (1:ℝ) < p := by exact_mod_cast (hP p b).one_lt
  have hsq : (p:ℝ)^2 < D := by
    cases u
    · have h : (p:ℝ) < z := by exact_mod_cast c
      nlinarith [a rfl]
    · have v : (p:ℝ)^2 < D/p := rosserTerms_lower_level d
      rw [lt_div_iff₀ (by linarith : 0 < (p:ℝ))] at v
      exact lt_of_le_of_lt (le_mul_of_one_le_right (sq_nonneg _) hp.le) v
  exact ⟨hsq,(lt_div_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by nlinarith)⟩

theorem fits (hP : ∀ p ∈ P, Nat.Prime p) (e : ps ∈ rosserTerms P z u D)
    (hD : 1 < D) (hr : 1 ≤ R) (hs : 1 ≤ S) (hw : 1 ≤ w) (hb : D*w ≤ R*S)
    (small : ∀ p ∈ ps.drop j, (p:ℝ) ≤ w) (eq : assign j R ps = (xs,ys)) :
    (xs.prod:ℝ) ≤ R ∧ (ys.prod:ℝ) ≤ S := by
  induction j generalizing R S z D u ps xs ys with
  | zero =>
    have a := mem_rosserTerms_prod_lt P (fun q hq => (hP q hq).two_le) z u D hD e
    exact contiguous_fits hP (valid_member e) hr hs
      ((mul_le_mul_of_nonneg_right a.le (by linarith : 0 ≤ w)).trans hb) small eq
  | succ j ih =>
    cases ps with
    | nil =>
      rw [assign] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa using And.intro hr hs
    | cons p ps =>
      obtain ⟨_,hp,_,e'⟩ := rosser_cons.mp e
      obtain ⟨sq,hi⟩ := square_room hP e
      have pos : 0 < (p:ℝ) := by exact_mod_cast (hP _ hp).pos
      have st : ∀ q ∈ ps.drop j, (q:ℝ) ≤ w := by simpa using small
      rw [assign] at eq
      split_ifs at eq with le
      · have ha : D/p*w ≤ R/p*S := by
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hb pos.le
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have h := ih e' hi ((one_le_div pos).mpr le) hs ha st Prod.mk.eta.symm
        rw [List.prod_cons,Nat.cast_mul,mul_comm]
        exact ⟨(le_div_iff₀ pos).mp h.1,h.2⟩
      · have ge : (p:ℝ) ≤ S := by
          have a := (le_mul_of_one_le_right (by linarith : 0 ≤ D) hw).trans hb
          by_contra! lt
          have b := mul_lt_mul (not_le.mp le) lt.le (by linarith : 0 < S) pos.le
          nlinarith
        have ha : D/p*w ≤ R*(S/p) := by
          rw [div_mul_eq_mul_div,← mul_div_assoc]
          exact div_le_div_of_nonneg_right hb pos.le
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have h := ih e' hi hr ((one_le_div pos).mpr ge) ha st Prod.mk.eta.symm
        rw [List.prod_cons,Nat.cast_mul,mul_comm]
        exact ⟨h.1,(le_div_iff₀ pos).mp h.2⟩


theorem drop_power (hP : ∀ p ∈ P, Nat.Prime p) (h : Chain P z ps)
    (e : p ∈ ps.drop j) : (p:ℝ)^j ≤ (ps.prod:ℝ) := by
  induction j generalizing z ps with
  | zero =>
    have a : 0 < ps.prod := by exact_mod_cast h.positive hP
    rw [pow_zero]
    exact_mod_cast a
  | succ j ih =>
    cases ps with
    | nil => simp at e
    | cons q ps =>
      rw [List.drop_succ_cons] at e
      have ht := (chain_cons.mp h).2.2
      have hp : (p:ℝ) ≤ q := by
        exact_mod_cast (ht.letters p (List.mem_of_mem_drop e)).2.le
      rw [List.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul hp (ih ht e) (by positivity) (by positivity)

theorem fits_power (hP : ∀ p ∈ P, Nat.Prime p) (e : ps ∈ rosserTerms P z u D)
    (hD : 1 < D) (hr : 1 ≤ R) (hs : 1 ≤ S) (hw : 1 ≤ w) (hb : D*w ≤ R*S)
    (large : D ≤ w^j) (eq : assign j R ps = (xs,ys)) :
    (xs.prod:ℝ) ≤ R ∧ (ys.prod:ℝ) ≤ S := by
  refine fits hP e hD hr hs hw hb ?_ eq
  intro p hp
  have lt := mem_rosserTerms_prod_lt P (fun q hq => (hP q hq).two_le) z u D hD e
  have h := (drop_power hP (valid_member e) hp).trans_lt (lt.trans_le large)
  exact le_of_not_gt fun hv => h.not_ge (pow_le_pow_left₀ (by linarith) hv.le _)

structure Pieces (ps : List ℕ) (v : List ℕ × List ℕ) : Prop where
  left : v.1.Sublist ps
  right : v.2.Sublist ps
  prod : v.1.prod * v.2.prod = ps.prod
  size : v.1.length + v.2.length = ps.length
  cover : ∀ q ∈ ps, q ∈ v.1 ∨ q ∈ v.2

theorem Pieces.start (ps : List ℕ) : Pieces ps ([],ps) := ⟨by simp,by simp,by simp,by simp,by simp⟩

theorem Pieces.L {v : List ℕ × List ℕ} (h : Pieces ps v) (p : ℕ) :
    Pieces (p :: ps) (putL p v) :=
  ⟨h.left.cons_cons _, h.right.cons _,by simp [putL,mul_assoc,h.prod],by simp [putL,add_right_comm _ 1,h.size],
   fun q hq => by
     rcases List.mem_cons.mp hq with rfl|e
     · simp [putL]
     · exact (h.cover q e).imp (List.mem_cons_of_mem _) id⟩

theorem Pieces.goRight {v : List ℕ × List ℕ} (h : Pieces ps v) (p : ℕ) :
    Pieces (p :: ps) (putR p v) :=
  ⟨h.left.cons _, h.right.cons_cons _,by simp only [putR,List.prod_cons]; rw [mul_left_comm,h.prod],
    by simp [putR,← add_assoc,h.size],
   fun q hq => by
     rcases List.mem_cons.mp hq with rfl|e
     · simp [putR]
     · exact (h.cover q e).imp id (List.mem_cons_of_mem _)⟩

theorem contiguous_split (R : ℝ) (ps : List ℕ) : Pieces ps (contiguous R ps) := by
  induction ps generalizing R with
  | nil => exact Pieces.start []
  | cons p ps ih =>
    rw [contiguous]
    split
    · exact (ih _).L _
    · exact Pieces.start _

theorem pieces (j : ℕ) (R : ℝ) (ps : List ℕ) : Pieces ps (assign j R ps) := by
  induction j generalizing R ps with
  | zero => exact contiguous_split _ _
  | succ j ih =>
    cases ps with
    | nil => exact Pieces.start _
    | cons p ps =>
      rw [assign]
      split
      · exact (ih _ _).L _
      · exact (ih _ _).goRight _


end
end Erdos287.Scheme13CapPack
