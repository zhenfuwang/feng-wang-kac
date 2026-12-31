import FengWangKac.BoltzmannHSEwResidual

/-! # Stability of weighted information under smoothing -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}
open Approximation
variable {ψ : Velocity → ℝ} {m : ℕ} {seq seq' : ℕ → Velocity → ℝ}

theorem info_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => info (seq n)) atTop (𝓝 (info f)) := by
  refine Tendsto.const_mul _ ?_
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (weighted_energy_int (hs n)).aestronglyMeasurable)
    ((sixth_bell (hs 0).bounds.decay C).const_mul (L^2/4))
    (fun n => ae_of_all _ (weighted_energy_bound (hs n)))
    (ae_of_all _ fun v => (energy_limit hs ht v).const_mul (weight v))

theorem info_continuous (hu : LogSolution b γ u T c C a A L) :
    ContinuousOn (fun t => info (u t)) (Icc 0 T) := by
  intro t ht
  apply tendsto_of_seq_tendsto
  intro ts hs
  have he : ∀ᶠ n in atTop, ts n ∈ Icc 0 T := hs.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  apply info_limit (fun n => hu.slice _ (hN (n+N) (Nat.le_add_left _ _)))
  intro v
  exact ((hu.continuous_time v t ht).tendsto.comp hs).comp (tendsto_add_atTop_nat N)

theorem fourth_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => Relaxation.moment 4 (seq n)) atTop (𝓝 (Relaxation.moment 4 f)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (Relaxation.weight_int (hs n) (by decide : 0 < 4)).aestronglyMeasurable)
    (Continuation.power_bell 2 (hs 0).bounds.decay C)
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (ht v).const_mul _)
  rw [Real.norm_of_nonneg (Relaxation.weight_nonneg (hs n).density _ _)]
  exact mul_le_mul_of_nonneg_left ((hs n).bounds.upper _) (pow_nonneg (bracket_pos v).le 4)

theorem charge_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (K : ℝ) (m : ℕ) :
    Tendsto (fun n => charge K m (seq n)) atTop (𝓝 (charge K m f)) :=
  ((((tendsto_const_nhds (x := 1)).add (information_limit hs ht)).pow m).const_mul K |>.mul
    (((tendsto_const_nhds (x := 1)).add (fourth_limit hs ht)).pow m)).mul
      ((tendsto_const_nhds (x := 1)).add (info_limit hs ht))

theorem residual_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (hs' : ∀ n, LogSlice (seq' n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (ht' : ∀ v, Tendsto (fun n => seq' n v) atTop (𝓝 (g v)))
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Tendsto (fun n => residual b γ (seq n) (seq' n) r) atTop (𝓝 (residual b γ f g r)) := by
  have ha := (hs 0).bounds.decay
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (residual_int (hs n) (hs' n) hb hγ r).aestronglyMeasurable)
    (((sixth_bell ha C).const_mul (2*|r|)).add''
      (sixth_bell (half_pos (half_pos ha)) (fluxConstant L C a b)))
    (fun n => ae_of_all _ (residual_bound (hs n) (hs' n) hb hγ r))
    (ae_of_all _ fun v => ?_)
  exact ((((ht v).sub (ht' v)).const_mul r).sub (source_limit hs ht hb hγ v)).abs.const_mul _

theorem WorkBound.inequality (hw : WorkBound b γ ν₀ K m) (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hr : 0 ≤ r) :
    r * (info f - info g) ≤ charge K m f + scale (4*L) * residual b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := (info_limit hF hf').sub (info_limit hG hg')
  have he := residual_limit hF hG hf' hg' hb.folded hγ r
  exact le_of_tendsto_of_tendsto' (hi.const_mul r)
    ((charge_limit hF hf' K m).add (he.const_mul _))
    (fun n => hw.tangent (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hr)

end FengWangKac.Boltzmann.Fisher.Weighted
