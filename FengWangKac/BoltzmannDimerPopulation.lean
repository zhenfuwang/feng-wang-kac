import FengWangKac.BoltzmannDimerRefresh

/-! # Reduction of matching moments to the number of active labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

variable (D) (μ)

def mA (m : ℕ) := D.squareMass μ (univ : Finset (Fin m))
def mB (m : ℕ) := D.mixed μ (univ : Finset (Fin m))
def mC (m : ℕ) := D.separate μ (univ : Finset (Fin m))
def mD (m : ℕ) := D.together μ (univ : Finset (Fin m))

def act (u : Velocity → ℝ) (x : Velocity) := ∫ z, D.kernel (x,z) * u z ∂μ

theorem collect (I : Finset (Fin n)) (hm : I.card = m) (x : Velocity)
    (F : Fin n → Velocity → ℝ) (g : Velocity → ℝ) (he : ∀ i ∈ I, ∀ z, F i z = g z) :
    (∑ i ∈ I, ∫ z, D.edge (x,z) * F i z ∂μ) = m * (N:ℝ)⁻¹ * D.act μ g x := by
  calc
    _ = ∑ _i ∈ I, (N:ℝ)⁻¹ * D.act μ g x := by
      refine sum_congr rfl fun i hi => ?_
      simp_rw [edge,he i hi,mul_assoc,integral_const_mul,act]
    _ = _ := by rw [sum_const,nsmul_eq_mul,hm,mul_assoc]

structure BySize (m : ℕ) : Prop where
  sq : ∀ {n : ℕ} (I : Finset (Fin n)), I.card = m → D.squareMass μ I = D.mA μ m
  left : ∀ {n : ℕ} (I : Finset (Fin n)), I.card = m → ∀ x, D.mixed μ I x = D.mB μ m x
  both : ∀ {n : ℕ} (I : Finset (Fin n)), I.card = m → ∀ x y,
    D.separate μ I x y = D.mC μ m x y
  same : ∀ {n : ℕ} (I : Finset (Fin n)), I.card = m → ∀ x y,
    D.together μ I x y = D.mD μ m x y

variable [IsProbabilityMeasure μ]

theorem bySize (m : ℕ) : D.BySize μ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hcard : (univ : Finset (Fin m)).card = m := by simp
    have prev {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) {i : Fin n} (hi : i ∈ I) :
        D.BySize μ (m-1) ∧ (I.erase i).card = m-1 := by
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      exact ⟨ih _ (by omega),by rw [card_erase_of_mem hi,hm]⟩
    have eqA {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) :
        D.squareMass μ I = if m = 0 then 1 else ∫ z, D.mC μ (m-1) z z ∂μ := by
      split
      · next h => rw [Finset.card_eq_zero.mp (hm.trans h),D.squareMass_empty μ]
      next h =>
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
        obtain ⟨hp,he⟩ := prev I hm hi
        rw [D.squareMass_erase μ hi]
        simp_rw [hp.both _ he]
    have sq {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) : D.squareMass μ I = D.mA μ m :=
      (eqA I hm).trans (eqA _ hcard).symm
    have eqB {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) (x : Velocity) :
        D.mixed μ I x = D.single x * D.mA μ m + m * (N:ℝ)⁻¹ * D.act μ (D.mB μ (m-1)) x := by
      rw [D.mixed_step μ,sq I hm]
      apply congrArg₂ (· + ·) rfl
      refine D.collect μ I hm x _ _ fun i hi z => ?_
      obtain ⟨hp,he⟩ := prev I hm hi
      exact hp.left _ he z
    have left {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) (x : Velocity) :
        D.mixed μ I x = D.mB μ m x := (eqB I hm x).trans (eqB _ hcard x).symm
    have eqC {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) (x y : Velocity) :
        D.separate μ I x y = D.single x * D.mB μ m y + m * (N:ℝ)⁻¹ *
          D.act μ (fun z => D.mD μ (m-1) y z) x := by
      rw [D.separate_step μ,left I hm]
      apply congrArg₂ (· + ·) rfl
      refine D.collect μ I hm x _ _ fun i hi z => ?_
      obtain ⟨hp,he⟩ := prev I hm hi
      exact hp.same _ he _ z
    have eqD {n : ℕ} (I : Finset (Fin n)) (hm : I.card = m) (x y : Velocity) :
        D.together μ I x y = D.single x * D.mB μ m y + D.edge (x,y) * D.mA μ m +
          m * (N:ℝ)⁻¹ * D.act μ (fun z => D.mC μ (m-1) z y) x := by
      rw [D.together_step μ,left I hm,sq I hm]
      apply congrArg₂ (· + ·) rfl
      refine D.collect μ I hm x _ _ fun i hi z => ?_
      obtain ⟨hp,he⟩ := prev I hm hi
      exact hp.both _ he z _
    exact ⟨sq,left,fun I hm x y => (eqC I hm x y).trans (eqC _ hcard x y).symm,
      fun I hm x y => (eqD I hm x y).trans (eqD _ hcard x y).symm⟩

end Dimer

end Matching

end FengWangKac.Boltzmann
