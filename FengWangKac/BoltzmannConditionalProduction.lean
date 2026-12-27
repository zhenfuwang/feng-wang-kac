import FengWangKac.BoltzmannConditionalLog

/-! # The full production as an average over conditional laws -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}

def label₀ (hm : 2 ≤ m) : Fin m := ⟨0,by omega⟩
def label₁ (hm : 2 ≤ m) : Fin m := ⟨1,by omega⟩

theorem labels_ne (hm : 2 ≤ m) : label₀ hm ≠ label₁ hm := by simp [label₀,label₁]

def trial (W : Rate) (f : Velocity → ℝ) (m : ℕ) (Q : Configuration m → ℝ) :=
  if hm : 2 ≤ m then
    logPair W Q (tensorDensity f) (label₀ hm) (label₁ hm) -
      2 * marginalMean Q (label₀ hm) (projection W f)
  else 0

structure TrialTerms (W : Rate) (Q : Configuration m → ℝ) (f : Velocity → ℝ)
    (hm : 2 ≤ m) : Prop where
  logarithm : LogFinite W Q f (labels_ne hm)
  first : Integrable (fun Y => Q Y * projection W f (Y (label₀ hm)))

structure LogProduction (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (k : Fin n) : Prop where
  pair : ∀ i l : Fin n, ∀ hi : i ≠ l, LogFinite W F f hi
  first : Integrable (fun V => F V * projection W f (V k))

theorem FiniteProduction.log_production {k : Fin n} (h : FiniteProduction W F f k) :
    LogProduction W F f k := ⟨fun _ _ hi => h.log_finite hi,h.first⟩

theorem LogProduction.section_trial {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (e : Fin j ⊕ Fin m ≃ Fin n) (hm : 2 ≤ m) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * trial W f m (conditional J x)
    Integrable g ∧ (∫ x, g x) = 2 * production W F f k ∧
      ∀ᵐ x ∂volume, 0 < leftMarginal J x → TrialTerms W (conditional J x) f hm := by
  intro J g
  let i := label₀ hm
  let l := label₁ hm
  have hi : i ≠ l := labels_ne hm
  obtain ⟨hl,el,al⟩ := (hg.pair _ _ (tail_ne e hi)).section_log hF hf
  obtain ⟨hp,ep,ap⟩ := section_mean hF hf e i (marginal_integrable he hg.first (tailIndex e i))
  let A := fun x => leftMarginal J x * logPair W (conditional J x) (tensorDensity f) i l
  let B := fun x => leftMarginal J x * marginalMean (conditional J x) i (projection W f)
  have h : g = fun x => A x - 2 * B x := by
    funext x
    simp only [g,trial,dif_pos hm,A,B,i,l,mul_sub,mul_left_comm (leftMarginal J x) 2]
  rw [h]
  refine ⟨hl.sub (hp.const_mul 2),?_,?_⟩
  · rw [integral_sub hl (hp.const_mul 2),integral_const_mul,el,ep,
      twice_production W hn he hf (tail_ne e hi)]
  filter_upwards [al,ap] with x hx hy ha using ⟨hx ha,hy ha⟩

theorem LogProduction.conditional_trial {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (hj : j ≤ n) (hm : 2 ≤ n-j) :
    Integrable (fun x => marginalDensity hj F x * trial W f (n-j) (remainderLaw hj F x)) ∧
      conditionalMean F (trial W f) j = 2 * production W F f k ∧
      ∀ᵐ x ∂volume, 0 < marginalDensity hj F x → TrialTerms W (remainderLaw hj F x) f hm := by
  rw [conditionalMean,dif_pos hj]
  exact hg.section_trial he hF hf hn (splitAt hj) hm

theorem LogProduction.averaged_trial {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) : averaged F (trial W f) = 2 * production W F f k := by
  have hh (j : ℕ) (hj : j < n/2) :
      conditionalMean F (trial W f) j = 2 * production W F f k :=
    (hg.conditional_trial he hF hf hn (j := j) (by omega) (by omega)).2.1
  rw [averaged,halfMean_congr hh,halfMean,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (show n/2 ≠ 0 by omega))]

end FengWangKac.Boltzmann
