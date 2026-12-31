import FengWangKac.BoltzmannPowerWeightProduction

/-! # Smooth approximation of the polynomial test and the production bound -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)

theorem info_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => (info j₀) (seq n)) atTop (𝓝 ((info j₀) f)) := by
  refine Tendsto.const_mul _ ?_
  exact tendsto_integral_of_dominated_convergence _
    (fun n => ((weighted_energy_int j₀) (hs n)).aestronglyMeasurable)
    (((envelope_bell j₀) (hs 0).bounds.decay C).const_mul (L^2/4))
    (fun n => ae_of_all _ ((weighted_energy_bound j₀) (hs n)))
    (ae_of_all _ fun v => (energy_limit hs ht v).const_mul ((weight j₀) v))

theorem info_continuous (hu : LogSolution b γ u T c C a A L) :
    ContinuousOn (fun t => (info j₀) (u t)) (Icc 0 T) := by
  intro t ht
  apply tendsto_of_seq_tendsto
  intro ts hs
  have he : ∀ᶠ n in atTop, ts n ∈ Icc 0 T := hs.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  apply (info_limit j₀) (fun n => hu.slice _ (hN (n+N) (Nat.le_add_left _ _)))
  intro v
  exact ((hu.continuous_time v t ht).tendsto.comp hs).comp (tendsto_add_atTop_nat N)

theorem moment_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => Relaxation.moment (2*(j₀+1)) (seq n)) atTop (𝓝 (Relaxation.moment (2*(j₀+1)) f)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (Relaxation.weight_int (hs n) (by omega : 0 < 2*(j₀+1))).aestronglyMeasurable)
    (Continuation.power_bell (j₀+1) (hs 0).bounds.decay C)
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (ht v).const_mul _)
  rw [Real.norm_of_nonneg (Relaxation.weight_nonneg (hs n).density _ _)]
  exact mul_le_mul_of_nonneg_left ((hs n).bounds.upper _) (pow_nonneg (bracket_pos v).le (2*(j₀+1)))

theorem charge_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (K : ℝ) (m : ℕ) :
    Tendsto (fun n => (charge j₀) K m (seq n)) atTop (𝓝 ((charge j₀) K m f)) :=
  ((((tendsto_const_nhds (x := 1)).add (information_limit hs ht)).pow m).const_mul K |>.mul
    (((tendsto_const_nhds (x := 1)).add ((moment_limit j₀) hs ht)).pow m)).mul
      ((tendsto_const_nhds (x := 1)).add ((info_limit j₀) hs ht))

theorem residual_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (hs' : ∀ n, LogSlice (seq' n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (ht' : ∀ v, Tendsto (fun n => seq' n v) atTop (𝓝 (g v)))
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Tendsto (fun n => (residual j₀) b γ (seq n) (seq' n) r) atTop (𝓝 ((residual j₀) b γ f g r)) := by
  have ha := (hs 0).bounds.decay
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((residual_int j₀) (hs n) (hs' n) hb hγ r).aestronglyMeasurable)
    ((((envelope_bell j₀) ha C).const_mul (2*|r|)).add''
      ((envelope_bell j₀) (half_pos (half_pos ha)) (fluxConstant L C a b)))
    (fun n => ae_of_all _ ((residual_bound j₀) (hs n) (hs' n) hb hγ r))
    (ae_of_all _ fun v => ?_)
  exact ((((ht v).sub (ht' v)).const_mul r).sub (source_limit hs ht hb hγ v)).abs.const_mul _

variable {j₀} in
theorem WorkBound.inequality (hw : (WorkBound j₀) b γ ν₀ K m) (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hr : 0 ≤ r) :
    r * ((info j₀) f - (info j₀) g) ≤ (charge j₀) K m f + (scale j₀) (4*L) * (residual j₀) b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := ((info_limit j₀) hF hf').sub ((info_limit j₀) hG hg')
  have he := (residual_limit j₀) hF hG hf' hg' hb.folded hγ r
  exact le_of_tendsto_of_tendsto' (hi.const_mul r)
    (((charge_limit j₀) hF hf' K m).add (he.const_mul _))
    (fun n => hw.tangent (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hr)

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
