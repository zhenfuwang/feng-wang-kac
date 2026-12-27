import FengWangKac.BoltzmannVerySoftInverse

/-! # The one-particle gain marginal and its measurable dependence on time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

def gainMarginal (W : Rate) (f : Velocity → ℝ) (v : Velocity) :=
  ∫ w, averagedGain W f (v,w)

def marginalRatio (W : Rate) (f : Velocity → ℝ) (v : Velocity) :=
  gainMarginal W f v / f v

theorem gainMarginal_nonneg (W : Rate) (hf : PositiveDensity f) (v : Velocity) :
    0 ≤ gainMarginal W f v := integral_nonneg fun _ => averagedGain_nonneg W hf _

theorem marginalRatio_nonneg (W : Rate) (hf : PositiveDensity f) (v : Velocity) :
    0 ≤ marginalRatio W f v := div_nonneg (gainMarginal_nonneg _ hf _) (hf.pos _).le

theorem averagedGain_swap (W : Rate) (f : Velocity → ℝ) (p : Pair) :
    averagedGain W f p.swap = averagedGain W f p := by
  let R : Orthogonal := LinearIsometryEquiv.neg ℝ
  have he := (turn_preserving R).integral_comp' (fun σ => W (p.swap,σ)*outgoingMass f (p.swap,σ))
  change (∫ σ, W (p.swap,σ)*outgoingMass f (p.swap,σ) ∂surface) = _
  rw [← he]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change W (exchange (p,σ)) * outgoingMass f (exchange (p,σ)) = W (p,σ) * outgoingMass f (p,σ)
  rw [W.exchange_eq,outgoingMass,after_exchange,product_swap]
  rfl

theorem gainMarginal_measurable (W : Rate) (hm : Measurable f) :
    Measurable (gainMarginal W f) :=
  (measurable_averagedGain hm W).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_time_gain (W : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Pair => averagedGain W (u z.1) z.2) := by
  have hm : Measurable (fun z : (ℝ × Pair) × Direction =>
      W (z.1.2,z.2) * outgoingMass (u z.1.1) (z.1.2,z.2)) := by
    have he : Measurable (fun z : (ℝ × Pair) × Direction => (z.1.2,z.2)) := by fun_prop
    have ho := continuous_outgoing.measurable.comp he
    exact (W.measurable.comp he).mul
      ((hu.comp ((measurable_fst.comp measurable_fst).prodMk ho.fst)).mul
        (hu.comp ((measurable_fst.comp measurable_fst).prodMk ho.snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem measurable_time_marginal (W : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Velocity => gainMarginal W (u z.1) z.2) := by
  have hm : Measurable (fun z : (ℝ × Velocity) × Velocity =>
      averagedGain W (u z.1.1) (z.1.2,z.2)) :=
    (measurable_time_gain W hu).comp (by fun_prop :
      Measurable (fun z : (ℝ × Velocity) × Velocity => (z.1.1,(z.1.2,z.2))))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_time_ratio (W : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Velocity => marginalRatio W (u z.1) z.2) :=
  (measurable_time_marginal W hu).div hu

theorem LogSlice.gain_row (h : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (v : Velocity) : Integrable (fun w => averagedGain W f (v,w)) := by
  have hk := hw.nonneg
  refine ((gaussian_integrable_velocity h.bounds.decay).const_mul (K*C^2)).mono'
    ((measurable_averagedGain h.continuous.measurable W).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (averagedGain_nonneg W h.density _),mul_assoc]
  exact (h.bounds.gain hw _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pairBell_right h.bounds.decay (v,w)) (sq_nonneg _)) hk)

end FengWangKac.Boltzmann
