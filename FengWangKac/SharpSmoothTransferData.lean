import FengWangKac.SharpSmoothTransportMoment
import FengWangKac.SharpTailCommon

/-!
# Exchangeability and finite entropy for the transfer argument

All hypotheses on the particle densities other than the power moments
follow from the equation and the initial product densities.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {n : ℕ} {f : Velocity → ℝ} {F : ℝ → Configuration n → ℝ} {t l L : ℝ}

theorem product_exchangeability (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    (hf : GaussianProfile l L f) (hc : Continuous f)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) (ht : 0 ≤ t) :
    ExchangeableDensity (F t) := by
  have hr := radialInput_density hl hL hf hc n
  refine hF.exchangeable_of_tensor_ae ?_ h₀ ht
  intro P hP he s hs
  exact (WeakTransport.of_solution hF hr h₀ s).unique
    (WeakTransport.of_solution hP hr (he.symm.trans h₀) s) hn hs Filter.EventuallyEq.rfl

structure TransferLaw (P : Configuration n → ℝ) (f : Velocity → ℝ) : Prop where
  pair : EntropyPair P (tensorDensity f)
  exchangeable : ExchangeableDensity P
  positive : ∀ᵐ X ∂volume, 0 < P X

theorem transfer_law (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    {g : Velocity → ℝ} (hf : GaussianProfile l L f) (hc : Continuous f)
    (hg : GaussianProfile l L g) (hc' : Continuous g)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) (ht : 0 ≤ t) :
    TransferLaw (F t) g := by
  have hP := solution_envelope hl hL hf hc hn hF h₀ ht
  have hG := product_envelope hl hL hg hc' n
  exact ⟨hP.entropyPair hG (lt_min hl zero_lt_one)
    (zero_lt_one.trans (envelopeCost_gt_one _ hL)) hn,
    product_exchangeability hl hL hn hf hc hF h₀ ht,hP.pos⟩

end FengWangKac.Sharp
