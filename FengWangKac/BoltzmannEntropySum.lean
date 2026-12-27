import FengWangKac.BoltzmannPairEntropy
import FengWangKac.BoltzmannProjection

/-! # Summing the projected pair kernels in the entropy identity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

def pairAverage (K : Pair → ℝ) (V : Configuration n) :=
  ((n:ℝ)-1)⁻¹ * pairs (fun i j => K (extract i j V))

theorem pairAverage_centered (hn : 2 ≤ n) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    pairAverage (centered W f) V = pairAverage (excess W f) V - ∑ i, projection W f (V i) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (n:ℝ)-1 ≠ 0 := by linarith
  have he (i j : Fin n) : centered W f (extract i j V) =
      excess W f (extract i j V) - (projection W f (V i) + projection W f (V j)) := by
    simp only [centered,extract,sub_add_eq_sub_sub]
  unfold pairAverage
  simp_rw [he]
  rw [pairs_sub,pair_projection (fun i => projection W f (V i)),mul_sub,inv_mul_cancel_left₀ hn₁]

theorem pairAverage_integral {K : Pair → ℝ}
    (hi : ∀ i j : Fin n, i < j → Integrable (fun V => F V * K (extract i j V))) :
    Integrable (fun V => F V * pairAverage K V) ∧
    (∫ V, F V * pairAverage K V) =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => ∫ V, F V * K (extract i j V)) := by
  have he (V : Configuration n) : F V * pairAverage K V =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => F V * K (extract i j V)) := by
    rw [pairAverage,mul_left_comm]
    simp only [pairs,Finset.mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  let H (i j : Fin n) (V) := F V * K (extract i j V)
  refine ⟨(integrable_pairs (H := H) hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_pairs (H := H) hi]

structure FiniteProduction (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (k : Fin n) : Prop where
  pair : ∀ i j : Fin n, ∀ h : i ≠ j, (W.particle h).FiniteTerms F (tensorDensity f)
  first : Integrable (fun V => F V * projection W f (V k))

theorem FiniteProduction.sum (hi : FiniteProduction W F f k) (hf : PositiveDensity f) :
    Integrable (fun V => F V * pairAverage (excess W f) V) ∧
    (∫ V, F V * pairAverage (excess W f) V) =
      ((n:ℝ)-1)⁻¹ * (pairs (logPair W F (tensorDensity f)) +
        pairs (costPair W F (tensorDensity f))) := by
  obtain ⟨hh,he⟩ := pairAverage_integral (F := F) (K := excess W f)
    fun i j h => excess_integrable hf h.ne (hi.pair i j h.ne).excess
  refine ⟨hh,he.trans ?_⟩
  rw [← pairs_add]
  exact congrArg (_ * ·) (pairs_agree fun i j h => (pair_entropy hf h.ne (hi.pair i j h.ne)).symm)

theorem FiniteProduction.centered_sum (hi : FiniteProduction W F f k) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (hs : ExchangeableDensity F) :
    Integrable (fun V => F V * pairAverage (centered W f) V) ∧
    (∫ V, F V * pairAverage (centered W f) V) =
      ((n:ℝ)-1)⁻¹ * (pairs (logPair W F (tensorDensity f)) +
        pairs (costPair W F (tensorDensity f))) - n * marginalMean F k (projection W f) := by
  simp_rw [pairAverage_centered hn,mul_sub]
  obtain ⟨ha,hb⟩ := hi.sum hf
  obtain ⟨hc,hd⟩ := sum_marginal hs hi.first
  refine ⟨ha.sub hc,?_⟩
  rw [integral_sub ha hc,hb,hd]

end FengWangKac.Boltzmann
