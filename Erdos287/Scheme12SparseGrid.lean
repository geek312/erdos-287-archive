import Erdos287GapTheory.GrowingCap

/-!
# Twelve rows for the sparse configuration

All finite checks reduce in the kernel. The final height comparison is
symbolic at the outer power, even for the fixed block size. Construction
of the translate is a separate step.
-/
namespace Erdos287.Scheme12SparseGrid

def position : Fin 12 → ℕ := ![0,2,4,8,10,12,18,20,48,50,158,160]

def R : ℕ :=
  13359272760049143586657308698897544728710448939652220688530350936001419736446921014383420550138615004651344753917846255480304063232000

def c : ℕ :=
  1634080324994767470350446691453899017630380280381554286019629035996225158711173138448659581898672990160722188218197668364457912003455

def ordinate : Fin 12 → ℕ :=
  ![0,1,3,9,17,45,1665,29985,623745,3466305,10300545,2*R-c]

def spacing : Fin 5 → ℕ := ![2,3,7,22,77]

def row : Fin 5 → Fin 5 → Fin 12 :=
  ![![0,1,2,3,4],![0,1,2,4,5],![0,1,2,6,7],![0,1,2,8,9],![0,1,2,10,11]]

theorem profile_bounds :
    position 0 = 0 ∧ ordinate 0 = 0 ∧ 2^442 ≤ R ∧ R < 2^443 ∧ c < R ∧
    (∀ i, position i ≤ 164 ∧ ordinate i ≤ 2^444) ∧
    (∀ i h : Fin 12, i < h → position i < position h ∧ ordinate i < ordinate h) := by
  decide +kernel

theorem divisible :
    ∀ i h : Fin 12, i < h → ordinate h - ordinate i ∣ ordinate 11 - ordinate i := by
  decide +kernel

theorem common_offset (i h : Fin 12) (ih : i < h) :
    (↑(ordinate h - ordinate i) : ℤ) ∣ (ordinate i : ℤ) + -(ordinate 11 : ℤ) := by
  have le : ordinate i ≤ ordinate 11 :=
    if z : i < 11 then (profile_bounds.2.2.2.2.2.2 i 11 z).2.le
    else le_of_eq (congrArg ordinate (by omega))
  have hit : (↑(ordinate h - ordinate i) : ℤ) ∣ ((ordinate 11 - ordinate i : ℕ) : ℤ) := by
    exact_mod_cast divisible i h ih
  rw [Nat.cast_sub le] at hit
  rw [← sub_eq_add_neg]
  simpa only [neg_sub] using (dvd_neg.mpr hit)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem distinct_secants :
    ∀ i h : Fin 12, i < h → ∀ j l : Fin 12, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l := by
  decide +kernel

theorem row_profile :
    ∀ a : Fin 5, (∀ i j : Fin 5, i < j → row a i < row a j) ∧
      ∀ i : Fin 5, position (row a i) = 2 * (![0,1,2,spacing a+2,spacing a+3] i) := by
  decide +kernel

theorem row_separation :
    ∀ a i j : Fin 5, i < j →
    ∃ l : Fin 81, position (row a j) - position (row a i) = 2 * l.val ∧
      ((1 ≤ l.val ∧ l.val ≤ 2) ∨ (spacing a ≤ l.val ∧ l.val ≤ spacing a+3)) := by
  decide +kernel


def m : ℕ := 2^870
def b : ℕ := 2^444
def J : ℕ := 24*m^2+1
def P : ℕ := (2*b+10001)*(J+1)
def Y : ℕ := 164*P+J
def E : ℕ := 66*m^2
def logBound : ℕ := 2*(b*Y+1)+Nat.clog 2 (Y+1)

theorem ceil_log_y : Nat.clog 2 (Y+1) = 2197 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (by decide +kernel))
  have h : ¬ Nat.clog 2 (Y+1) ≤ 2196 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    decide +kernel
  exact Nat.lt_of_not_ge h

theorem height_bound :
    2^5261 ≤ 12*m*(1+E*(2*(b*Y+1)+Nat.clog 2 (Y+1))) ∧ 12*m*(1+E*(2*(b*Y+1)+Nat.clog 2 (Y+1))) < 2^5262 := by
  rw [ceil_log_y]
  decide +kernel

private theorem combine_power (n j : ℕ) :
    4^n * 2^j = 2^(2*n+j) := by
  rw [pow_add,pow_mul]
  rfl

private theorem base_bound {T b Y : ℕ} (ht : b ≤ T) (t : T ≤ 4^(b*Y+1)) :
    b + T*Y ≤ 2^(2*(b*Y+1)+Nat.clog 2 (Y+1)) := by
  have powY : Y+1 ≤ 2^Nat.clog 2 (Y+1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  calc
    _ ≤ T*(Y+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]; exact Nat.add_le_add_left ht _
    _ ≤ 4^(b*Y+1) * 2^Nat.clog 2 (Y+1) := Nat.mul_le_mul t powY
    _ = 2^(2*(b*Y+1)+Nat.clog 2 (Y+1)) := combine_power (b*Y+1) (Nat.clog 2 (Y+1))

private theorem outer_bound {U D h e s z : ℕ} (hu : U ≤ D^s)
    (hd : D ≤ 2*z^e) (hz : z ≤ 2^h) {H : ℕ} (hh : s*(1+e*h) < H) : U < 2^H := by
  have hd' : D ≤ 2^(1+e*h) := by
    rw [pow_add,pow_one,Nat.mul_comm e h,pow_mul]
    exact hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _))
  apply lt_of_le_of_lt (hu.trans (Nat.pow_le_pow_left hd' _))
  rw [← pow_mul,Nat.mul_comm _ s]
  exact Nat.pow_lt_pow_right (by decide) hh

theorem product_bound {T D U : ℕ} (ht : b ≤ T) (t : T ≤ 4^(b*Y+1))
    (hd : D ≤ 2*(b + T*Y)^E) (hu : U ≤ D^(12*m)) :
    U < 2^(2^5262 : ℕ) :=
  outer_bound (h:=2*(b*Y+1)+Nat.clog 2 (Y+1)) (z:=b+T*Y) (s:=12*m) (e:=E) (H:=2^5262)
    hu hd (base_bound (Y:=Y) ht t) height_bound.2


def T : ℕ := Nat.lcmUpto (b*Y+1)
def Z : ℕ := b + T*Y

theorem lcm_lower : b ≤ T := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr
    (show 1 ≤ b ∧ b ≤ b*Y+1 by decide +kernel))

private theorem prod_bound {g n D : ℕ} (v : Fin g × Fin n → ℕ) (h : ∀ i, v i ≤ D) :
    (∏ i, v i) ≤ D^(g*n) := by
  calc
    _ ≤ ∏ _i : Fin g × Fin n, D :=
      Finset.prod_le_prod' (fun i _ => h i)
    _ = D^(g*n) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin]

theorem site_product_bound (v : Fin 12 × Fin m → ℕ) (h : ∀ i, v i ≤ 2*(b+T*Y)^E) :
    (∏ i, v i) < 2^(2^5262 : ℕ) :=
  product_bound (T:=T) (D:=2*(b+T*Y)^E) lcm_lower
    (Erdos287GapTheory.lcmUpto_le_four_pow (b*Y+1)) le_rfl (prod_bound (D:=2*(b+T*Y)^E) v h)

end Erdos287.Scheme12SparseGrid
