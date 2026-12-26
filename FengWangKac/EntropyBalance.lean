import FengWangKac.LogGenerator

/-!
# From absolute to relative entropy dissipation

The pointwise calculation retains the divergence term from integration
by parts. Its integral vanishes by the weak score identity. Both the
absolute dissipation and the test of the master equation against the
logarithmic product have their original normalizations.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

def absoluteScore (f : Velocity → ℝ) (P : Configuration N → Configuration N)
    (V : Configuration N) := P V + productScore f V

/-- One unordered pair's contribution to the integration by parts identity. -/
def pairRemainder (f : Velocity → ℝ) (V p : Configuration N) (i j : Fin N) :=
  pairDefect f (V i) (V j) + ⟪p i - p j, collisionFlux f (V i) (V j)⟫_ℝ

def logTestDensity (f : Velocity → ℝ) (F : Configuration N → ℝ) (V : Configuration N) :=
  (kacGenerator (logTensor f) V + ∑ i, meanDefect f (V i)) * F V / N

def remainderDensity (f : Velocity → ℝ) (F : Configuration N → ℝ)
    (P : Configuration N → Configuration N) (V : Configuration N) :=
  (∑ i, ∑ j ∈ Ioi i, pairRemainder f V (P V) i j) * F V / (N : ℝ) ^ 2

private theorem coulomb_add_right (z p q : Velocity) :
    coulomb z (p + q) = coulomb z p + coulomb z q := by
  simp only [coulomb, inner_add_right, add_div, add_smul]
  module

theorem pairCost_absolute (f : Velocity → ℝ) (V p : Configuration N) (i j : Fin N) :
    pairCost V (p + productScore f V) i j =
      pairCost V p i j + pairCost V (productScore f V) i j +
      2 * ⟪p i - p j, collisionFlux f (V i) (V j)⟫_ℝ := by
  let q := productScore f V
  have hcross : ⟪q i - q j, coulomb (V i - V j) (p i - p j)⟫_ℝ =
      ⟪p i - p j, coulomb (V i - V j) (q i - q j)⟫_ℝ := by
    rw [coulomb_symmetric, real_inner_comm]
  change pairCost V (p + q) i j = pairCost V p i j + pairCost V q i j +
    2 * ⟪p i - p j, coulomb (V i - V j) (q i - q j)⟫_ℝ
  simp only [pairCost, Pi.add_apply, add_sub_add_comm, coulomb_add_right, inner_add_left,
    inner_add_right, hcross]
  ring

theorem collisionForm_absolute {f : Velocity → ℝ} (hp : ∀ v, 0 < f v)
    (V p : Configuration N) :
    collisionForm V (p + productScore f V) =
      collisionForm V p - collisionForm V (productScore f V) -
      2 * kacGenerator (logTensor f) V +
      2 * (∑ i, ∑ j ∈ Ioi i, pairRemainder f V p i j) / N := by
  have h (i j : Fin N) (hij : i < j) :
      pairCost V (p + productScore f V) i j =
        pairCost V p i j - pairCost V (productScore f V) i j -
        2 * pairGenerator (logTensor f) V i j + 2 * pairRemainder f V p i j := by
    rw [pairCost_absolute, pairRemainder, ← pairGenerator_logTensor hp hij.ne]
    ring
  have hs := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := Ioi i) rfl fun j hj => h i j (mem_Ioi.mp hj)
  simp only [collisionForm, filter_lt_eq_Ioi, hs, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, pairGenerator, kacGenerator]
  ring

variable {f : Velocity → ℝ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}

/-- Before integration the two occurrences of the mixed term are explicit. -/
theorem dissipationDensity_balance (hp : ∀ v, 0 < f v) (V : Configuration N) :
    dissipationDensity F P V =
      dissipationDensity F (absoluteScore f P) V + logTestDensity f F V +
      meanFieldDefect f V * F V - 2 * remainderDensity f F P V := by
  rw [dissipationDensity, dissipationDensity, absoluteScore, collisionForm_absolute hp,
    logTestDensity, meanFieldDefect_logTensor hp, remainderDensity]
  ring

/-- The cross term vanishes after integration by parts. Finiteness of the
relative dissipation then follows from the absolute and reference terms. -/
theorem dissipation_balance (hp : ∀ v, 0 < f v)
    (ha : Integrable (dissipationDensity F (absoluteScore f P)))
    (ht : Integrable (logTestDensity f F))
    (hv : Integrable (fun V => meanFieldDefect f V * F V))
    (hr : Integrable (remainderDensity f F P)) (hz : (∫ V, remainderDensity f F P V) = 0) :
    Integrable (dissipationDensity F P) ∧
    -dissipation F P + integratedDefect f F =
      -dissipation F (absoluteScore f P) - ∫ V, logTestDensity f F V := by
  have heq : dissipationDensity F P =
      fun V => dissipationDensity F (absoluteScore f P) V + logTestDensity f F V +
        meanFieldDefect f V * F V - 2 * remainderDensity f F P V :=
    funext (dissipationDensity_balance hp)
  have hi' : Integrable (fun V =>
      dissipationDensity F (absoluteScore f P) V + logTestDensity f F V) := ha.add ht
  have hi : Integrable (fun V => dissipationDensity F (absoluteScore f P) V + logTestDensity f F V +
      meanFieldDefect f V * F V) := hi'.add hv
  constructor
  · rw [heq]
    exact hi.sub (hr.const_mul 2)
  · unfold dissipation integratedDefect
    simp only [heq]
    rw [integral_sub hi (hr.const_mul 2), integral_add hi' hv,
      integral_add ha ht, integral_const_mul, hz]
    ring

end FengWangKac
