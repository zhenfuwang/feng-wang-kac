import FengWangKac.BoltzmannFisherShell

/-! # Disintegration of the collision law and the full three-dimensional spherical estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shell_integral (b : Angular) (γ : ℝ) (hp : Measurable P) :
    (∫⁻ x, ENNReal.ofReal (P x) ∂(full b γ).law) =
      ∫⁻ s, ENNReal.ofReal ((s.2:ℝ)^γ) * circle b (sectionAt P s) ∂shells := by
  have hm := (full b γ).measurable.ennreal_ofReal
  have hh := hp.ennreal_ofReal
  have hk := eventOf_preserving
  rw [Rate.law,lintegral_withDensity_eq_lintegral_mul _ hm hh]
  simp only [Pi.mul_apply]
  rw [← hk.lintegral_comp (hm.mul hh)]
  refine (lintegral_prod _ ((hm.mul hh).comp hk.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun s => ?_
  rw [circle,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have hs : speed (atDirection s z.1) ≠ 0 := by rw [speed_atDirection]; exact s.2.property.ne'
  change ENNReal.ofReal (full b γ (atDirection s z.1,z.2)) * _ = _
  rw [full_eq hs,speed_atDirection,cosine,incoming_atDirection,
    ENNReal.ofReal_mul (Real.rpow_nonneg s.2.property.le _),mul_assoc]
  rfl

theorem measurable_score (hf : Datum f C a L) : Measurable (logGradient f) :=
  ((InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
    (hf.logarithm.continuous_fderiv (by norm_num))).measurable

theorem measurable_rotation (hf : Datum f C a L) : Measurable (rotation f) := by
  have hc : Continuous (fun p : Pair => cross p.1 p.2) :=
    Continuum.continuous_cross continuous_fst continuous_snd
  have hm := measurable_score hf
  have ha : Measurable (fun p : Pair => (incoming p : Velocity)) :=
    measurable_subtype_coe.comp measurable_incoming
  have hb : Measurable (difference f) :=
    (hm.comp measurable_fst).sub (hm.comp measurable_snd)
  change Measurable ((fun p : Pair => cross p.1 p.2) ∘ (fun p => ((incoming p:Velocity),difference f p)))
  exact hc.measurable.comp (ha.prodMk hb)

theorem measurable_remainder (hf : Datum f C a L) (γ : ℝ) : Measurable (remainder γ f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hd := hf.smooth.continuous.measurable
  have hs := continuous_speed.measurable
  have hm : Measurable (product f f) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have h₁ := hm.comp (measurable_fst : Measurable (fun x : Event => x.1))
  have h₂ := hm.comp ha
  exact ((measurable_const.div (hs.comp measurable_fst)).pow_const (2:ℕ)).mul
    (((h₁.sub h₂).pow_const (2:ℕ)).div (h₁.add h₂))

theorem measurable_dissipation (hf : Datum f C a L) : Measurable (dissipation f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hd := hf.smooth.continuous.measurable
  have hr := measurable_rotation hf
  have hm : Measurable (product f f) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  exact (((hm.comp measurable_fst).add (hm.comp ha)).div_const _).mul
    (((hr.comp measurable_fst).sub (hr.comp ha)).norm.pow_const (2:ℕ))

theorem SphereGap.integrated (h : SphereGap (unfolded b) Λ) (hγ : γ^2 ≤ 4*Λ)
    (hf : Datum f C a L) :
    (∫⁻ x, ENNReal.ofReal (remainder γ f x) ∂(full b γ).law) ≤
      ∫⁻ x, ENNReal.ofReal (dissipation f x) ∂(full b γ).law := by
  rw [shell_integral b γ (measurable_remainder hf γ),shell_integral b γ (measurable_dissipation hf)]
  exact lintegral_mono (fun s => mul_le_mul_left' (h.fold.shell hγ hf s) _)

end Fisher

end FengWangKac.Boltzmann
