import FengWangKac.SharpLowerAdmissible

/-! # Exact normalization of the weak kernel in the Kac generator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

def testSum (φ : Velocity → ℝ) (V : Configuration n) := ∑ i, φ (V i)

theorem testSum_smooth (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (testSum (n := n) φ) :=
  ContDiff.sum fun i _ => hs.comp (contDiff_apply ℝ Velocity i)

theorem testSum_log (φ : Velocity → ℝ) :
    testSum (n := n) φ = logTensor (fun v => exp (φ v)) := by
  ext V
  rw [testSum,logTensor,tensorDensity,← exp_sum,log_exp]

theorem collision_of_test (φ : Velocity → ℝ) :
    collisionFlux (fun v => exp (φ v)) = testFlux φ := by
  have he : logDensity (fun v => exp (φ v)) = φ := funext fun _ => log_exp _
  funext x y
  rw [collisionFlux,logGradient,he]
  rfl

theorem pair_generator (φ : Velocity → ℝ) (hij : i ≠ j) {V : Configuration n}
    (hv : V i ≠ V j) :
    pairGenerator (testSum φ) V i j = 2 * weakKernel φ (V i,V j) := by
  let f := fun v => exp (φ v)
  have ht := pairGenerator_logTensor (f := f) (fun _ => exp_pos _) hij V
  have he : FengWangKac.pairCost V (productScore f V) i j =
      ⟪collisionFlux f (V i) (V j), logGradient f (V i) - logGradient f (V j)⟫_ℝ :=
    real_inner_comm _ _
  rw [pairDefect_eq,he] at ht
  have hh := add_right_cancel ht
  rw [show collisionFlux f = testFlux φ from collision_of_test φ] at hh
  rw [testSum_log,hh]
  simp only [weakKernel,hv,if_false,Prod.swap_prod_mk,directed]
  ring

theorem generator_ae (φ : Velocity → ℝ) :
    ∀ᵐ V : Configuration n ∂volume, kacGenerator (testSum φ) V = offTest (weakKernel φ) V := by
  have hs : ∀ᵐ V : Configuration n ∂volume, ∀ i j : Fin n, i ≠ j → V i ≠ V j := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_velocities_ne hij
  filter_upwards [hs] with V hv
  have he (i : Fin n) : (∑ j, pairGenerator (testSum φ) V i j) =
      2 * ∑ j ∈ Finset.univ.erase i, weakKernel φ (V i,V j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show pairGenerator (testSum φ) V i i = 0 by simp [pairGenerator],
      zero_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => pair_generator φ (Finset.mem_erase.mp hj).1.symm
      (hv i j (Finset.mem_erase.mp hj).1.symm)
  rw [kacGenerator_ordered]
  simp_rw [he]
  rw [← Finset.mul_sum,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

end FengWangKac.Sharp.Lower
