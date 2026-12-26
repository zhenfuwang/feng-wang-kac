import FengWangKac.SharpFirstFamily
import FengWangKac.SharpFirstEntropy

/-! # The local chain inequality for shifted entropy -/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp.First

variable {g f : ℝ → Velocity → ℝ} {χ : Velocity → ℝ} {R S : ℝ → ℝ → ℝ} {T : ℝ}

def localValue (χ g f : Velocity → ℝ) := ∫ v, χ v * value (g v) (f v)

def localSlope (χ : Velocity → ℝ) (g f : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  χ v * slope (g t v) (f t v)

def localOffset (χ : Velocity → ℝ) (g f : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  χ v * offset (g t v) (f t v)

theorem local_chain (ht : 0 ≤ T)
    (hχ : ∀ v, 0 ≤ χ v) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hg : ∀ t ∈ Icc 0 T, Integrable (g t) ∧ ∀ᵐ v ∂volume, 0 ≤ g t v)
    (hf : ∀ t ∈ Icc 0 T, PositiveDensity (f t))
    (hi : ∀ t ∈ Icc 0 T, Integrable (fun v => value (g t v) (f t v)))
    (hψ : TestFamily (localSlope χ g f) T) (hθ : TestFamily (localOffset χ g f) T)
    (hR : FrozenLaw g (localSlope χ g f) R T)
    (hS : FrozenLaw f (localOffset χ g f) S T) :
    IntervalIntegrable (fun s => R s s + S s s) volume 0 T ∧
    ∀ t ∈ Icc 0 T, localValue χ (g t) (f t) - localValue χ (g 0) (f 0) ≤
      ∫ s in (0:ℝ)..t, R s s + S s s := by
  apply hR.combine hS _ ht
  intro a b ha hab hb
  have hu : b ∈ Ioc 0 T := ⟨ha.trans_lt hab,hb⟩
  have h₁ : a ∈ Icc 0 T := ⟨ha,hab.le.trans hb⟩
  have h₂ : b ∈ Icc 0 T := Ioc_subset_Icc_self hu
  have hv (s) (hs : s ∈ Icc 0 T) := (hi s hs).bdd_mul
    hc.aestronglyMeasurable (hk.exists_bound_of_continuous hc)
  have hx (s) (hs : s ∈ Icc 0 T) := (hg s hs).1.bdd_mul
    (hψ.smooth b hu).continuous.aestronglyMeasurable
      ((hψ.compact b hu).exists_bound_of_continuous (hψ.smooth b hu).continuous)
  have hy (s) (hs : s ∈ Icc 0 T) := (hf s hs).integrable.bdd_mul
    (hθ.smooth b hu).continuous.aestronglyMeasurable
      ((hθ.compact b hu).exists_bound_of_continuous (hθ.smooth b hu).continuous)
  unfold localValue
  rw [← integral_sub (hv b h₂) (hv a h₁),← integral_sub (hx b h₂) (hx a h₁),
    ← integral_sub (hy b h₂) (hy a h₁),← integral_add ((hx b h₂).sub' (hx a h₁))
      ((hy b h₂).sub' (hy a h₁))]
  apply integral_mono_ae ((hv b h₂).sub' (hv a h₁))
    (((hx b h₂).sub' (hx a h₁)).add'' ((hy b h₂).sub' (hy a h₁)))
  filter_upwards [(hg a h₁).2,(hg b h₂).2] with v hv₁ hv₂
  have h := (increment hv₁ ((hf a h₁).pos v) hv₂ ((hf b h₂).pos v)).2
  unfold localSlope localOffset
  linarith only [mul_le_mul_of_nonneg_left h (hχ v)]

end FengWangKac.Sharp.First
