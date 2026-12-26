import FengWangKac.SharpLocalFiber

/-!
# Averaging a conditional pair bound

The right side of the pair estimate grows at most linearly in the
Lᵖ norm of the conditional likelihood. This is sufficient to average it
without any inverse moment hypothesis on the conditioning law.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open JointEntropyPair

variable {N j m : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ} {p C : ℝ}

def PairBound (f : Velocity → ℝ) (p C : ℝ) : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ Q : Configuration m → ℝ, ExchangeableDensity Q →
    EntropyPair Q (tensorDensity f) → Integrable (powerDensity Q (tensorDensity f) p) →
    pairExcess Q f ≤ C / (m:ℝ)^2 *
      (1 + (∫ y, powerDensity Q (tensorDensity f) p y) ^ p⁻¹)

theorem average_pair (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (e : Fin j ⊕ Fin m ≃ Fin N) (hm : 2 ≤ m) (hp : 1 < p)
    (hi : Integrable (powerDensity F (tensorDensity f) p)) (hC : 0 ≤ C) (hpair : PairBound f p C) :
    blockD F f (j+2) - 2 * blockD F f (j+1) + blockD F f j ≤
      C / (m:ℝ)^2 * (2 + ∫ V, powerDensity F (tensorDensity f) p V) := by
  let J := F ∘ joinBlocks e
  let W := powerDensity F (tensorDensity f) p ∘ joinBlocks e
  let H := fun x => ∫ y, W (x,y)
  have hJ := hF.split hf e
  have h₀ := hJ.left_pair
  have hW : Integrable W := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr hi
  have hH : Integrable H := hW.integral_prod_left
  have hsum : (∫ x, H x) = ∫ V, powerDensity F (tensorDensity f) p V :=
    (integral_prod W hW).symm.trans ((measurePreserving_joinBlocks e).integral_comp'
      (powerDensity F (tensorDensity f) p))
  obtain ⟨hg,he⟩ := block_second h hF hf e hm
  rw [← he]
  have hB := (h₀.integrable_left.add (h₀.integrable_right.add hH))
  refine (integral_mono_ae hg (hB.const_mul (C / (m:ℝ)^2)) ?_).trans_eq ?_
  · have hnn : ∀ᵐ x ∂volume, 0 ≤ H x := by
      have hnn' : ∀ᵐ z ∂volume, 0 ≤ W z := by
        filter_upwards [hJ.nonneg] with z hz
        have htz := tensorDensity_pos hf.pos (joinBlocks e z)
        exact mul_nonneg htz.le (Real.rpow_nonneg (div_nonneg hz htz.le) _)
      filter_upwards [Measure.ae_ae_of_ae_prod hnn'] with x hx
      exact integral_nonneg_of_ae hx
    filter_upwards [h₀.nonneg,hnn,h.conditional_exchangeable e,hJ.chain_rule,
      fiber_power hF hf e hi] with x hx hn hxq hq hw
    have ht := tensorDensity_pos hf.pos x
    change leftMarginal J x * pairExcess (conditional J x) f ≤
      C / (m:ℝ)^2 * (leftMarginal J x + (tensorDensity f x + H x))
    rcases hx.eq_or_lt with hz|hs
    · change 0 = leftMarginal J x at hz
      rw [← hz,zero_mul]
      positivity
    obtain ⟨hz,hz',hw'⟩ := hw hs
    have ha := root_average hs ht hz' hp
    change H x = _ at hw'
    rw [← hw'] at ha
    refine (mul_le_mul_of_nonneg_left (hpair hm _ hxq (hq.1 hs) hz) hs.le).trans ?_
    rw [mul_left_comm,mul_add (leftMarginal J x),mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) (by positivity)
  · rw [integral_const_mul,integral_add' h₀.integrable_left (h₀.integrable_right.add hH),
      integral_add' h₀.integrable_right hH,h₀.mass,h₀.reference_mass,hsum]
    ring

end FengWangKac.Sharp
