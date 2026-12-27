import FengWangKac.BoltzmannEnergyGibbs
import FengWangKac.InitialParticleFisher

/-! # Expectations and entropy inequalities for empirical averages -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {g : Velocity → ℝ}

def sampleSum (g : Velocity → ℝ) (V : Configuration n) := ∑ i, g (V i)
def sampleMean (g : Velocity → ℝ) (V : Configuration n) := (n:ℝ)⁻¹ * sampleSum g V
def expectation (F G : Configuration n → ℝ) := ∫ V, F V * G V

theorem measurable_sampleSum (hg : Measurable g) : Measurable (sampleSum (n := n) g) := by
  unfold sampleSum
  fun_prop

theorem measurable_sampleMean (hg : Measurable g) : Measurable (sampleMean (n := n) g) :=
  measurable_const.mul (measurable_sampleSum hg)

theorem sampleMean_int (hi : Integrable (fun V => F V * sampleSum g V)) :
    Integrable (fun V => F V * sampleMean g V) := by
  simp only [sampleMean,mul_left_comm (F _) (n:ℝ)⁻¹]
  exact hi.const_mul _

theorem sampleMean_eq (F : Configuration n → ℝ) (g : Velocity → ℝ) :
    expectation F (sampleMean g) = (n:ℝ)⁻¹ * expectation F (sampleSum g) := by
  simp only [expectation,sampleMean,mul_left_comm (F _) (n:ℝ)⁻¹,integral_const_mul]

theorem sampleMean_marginal (hs : ExchangeableDensity F)
    (hi : Integrable (fun V => F V * g (V i))) :
    Integrable (fun V => F V * sampleMean g V) ∧ expectation F (sampleMean g) = marginalMean F i g := by
  obtain ⟨hj,he⟩ := sum_marginal hs hi
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  refine ⟨sampleMean_int hj,?_⟩
  rw [sampleMean_eq,expectation]
  unfold sampleSum
  rw [he,inv_mul_cancel_left₀ hn]

theorem tensor_sampleMean (hf : PositiveDensity f) (hn : 0 < n)
    (hi : Integrable (fun v => f v * g v)) :
    Integrable (fun V : Configuration n => tensorDensity f V * sampleMean g V) ∧
    expectation (tensorDensity (N := n) f) (sampleMean g) = ∫ v, f v * g v := by
  let i : Fin n := ⟨0,hn⟩
  have he : ExchangeableDensity (tensorDensity (N := n) f) :=
    fun ρ => ae_of_all _ fun V => tensorDensity_permute f V ρ
  have hg := tensorDensity_coordinate (g := g) hf.integrable hf.mass
    (by simpa only [mul_comm] using hi) i
  have hh := sampleMean_marginal (g := g) (i := i) he (by simpa only [mul_comm] using hg.1)
  exact ⟨hh.1,hh.2.trans (by simpa only [marginalMean,mul_comm] using hg.2)⟩

theorem tensor_expWeight (f g : Velocity → ℝ) (s : ℝ) :
    expWeight (tensorDensity (N := n) f) (sampleSum g) s = tensorDensity (expWeight f g s) := by
  funext V
  simp only [expWeight,sampleSum,Finset.mul_sum,exp_sum,tensorDensity,Finset.prod_mul_distrib]

theorem empirical_gibbs (hn : 0 < n) (hF : EntropyPair F (tensorDensity f))
    (hs : 0 < s) (hi : Integrable (expWeight f g s))
    (hg : Integrable (fun V => F V * sampleSum g V)) :
    expectation F (sampleMean g) ≤
      (normalizedEntropy F (tensorDensity f) + log (∫ v, expWeight f g s v)) / s := by
  have he := tensorDensity_integrable (N := n) hi
  rw [← tensor_expWeight] at he
  have hh := (entropic_of_pair hF).gibbs hs he hg
  rw [tensor_expWeight,integral_tensorDensity,Real.log_pow] at hh
  rw [sampleMean_eq]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq ?_
  have ht : (n:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,mul_add,inv_mul_cancel_left₀ ht]
  rfl

end FengWangKac.Boltzmann
