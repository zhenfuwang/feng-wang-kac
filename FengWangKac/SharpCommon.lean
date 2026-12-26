import FengWangKac.HigherBernsteinBasic
import FengWangKac.SharpSmoothMarginalPower

/-! # The velocity representative of the first marginal -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp
open HigherBernstein

variable {n : ℕ} {hn : 1 ≤ n} {P : Configuration n → ℝ} {f : Velocity → ℝ} {p M : ℝ}

def oneVelocity (hn : 1 ≤ n) (P : Configuration n → ℝ) (v : Velocity) :=
  marginalDensity hn P (fun _ => v)

structure FirstRegular (hn : 1 ≤ n) (P : ℝ → Configuration n → ℝ)
    (g : ℝ → Velocity → ℝ) : Prop where
  repr : ∀ t, 0 ≤ t → g t =ᵐ[volume] oneVelocity hn (P t)
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (g t)
  cont : ∀ I : Word, ContinuousOn (fun z : ℝ × Velocity => partialD I (g z.1) z.2)
    (Ici 0 ×ˢ univ)

theorem oneVelocity_data (hn : 1 ≤ n) (h : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) :
    Integrable (oneVelocity hn P) ∧ (∀ᵐ v ∂volume, 0 ≤ oneVelocity hn P v) ∧
    (∫ v, oneVelocity hn P v) = 1 := by
  have hm := h.marginal hf hn
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  exact ⟨(he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hm.integrable_left,
    he.quasiMeasurePreserving.ae hm.nonneg,(he.integral_comp' _).trans hm.mass⟩

theorem oneVelocity_power (hn : 1 ≤ n) (h : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) (hp : 1 ≤ p)
    (hi : Integrable (powerDensity P (tensorDensity f) p))
    (hm : (∫ x, powerDensity P (tensorDensity f) p x) ≤ M) :
    Integrable (fun v => f v * (oneVelocity hn P v / f v)^p) ∧
    (∫ v, f v * (oneVelocity hn P v / f v)^p) ≤ M := by
  obtain ⟨hu,hv⟩ := power_marginal h hf hn hp hi
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  let W := powerDensity (marginalDensity hn P) (tensorDensity f) p
  have hw : (fun v => f v * (oneVelocity hn P v / f v)^p) =
      W ∘ (MeasurableEquiv.funUnique (Fin 1) Velocity).symm := by
    funext v
    simp [W,oneVelocity,powerDensity,tensorDensity,MeasurableEquiv.funUnique]
    exact Or.inl rfl
  rw [hw]
  exact ⟨(he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hu,
    (he.integral_comp' W).trans_le (hv.trans hm)⟩

end FengWangKac.Sharp
