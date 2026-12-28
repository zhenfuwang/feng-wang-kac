import FengWangKac.BoltzmannContinuationPeaks
import FengWangKac.BoltzmannAppendixWindow
import FengWangKac.BoltzmannAppendixExponential

/-! # Endpoint derivatives and joint continuity for stopped solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

theorem time_within (hu : LogSolution b γ u τ c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc 0 τ) (v : Velocity) :
    HasDerivWithinAt (fun r => u r v) (softQ b γ (u t) v) (Icc 0 τ) t := by
  have hc := Spread.collision_continuous hu hb hγ v
  have hi : IntervalIntegrable (fun r => softQ b γ (u r) v) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hm : StronglyMeasurableAtFilter (fun r => softQ b γ (u r) v) (𝓝[Icc 0 τ] t) :=
    ⟨Icc 0 τ,self_mem_nhdsWithin,hc.aestronglyMeasurable measurableSet_Icc⟩
  letI : Fact (t ∈ Icc 0 τ) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 τ) hi hm (hc _ ht)
  exact (hd.const_add (u 0 v)).congr (fun r hr => hu.equation v r hr) (hu.equation v t ht)

theorem joint (hu : LogSolution b γ u τ c C a A L) :
    ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ (univ : Set Velocity)) := by
  intro p hp
  have ht := hu.continuous_time p.2
  have he := (ht.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Icc 0 τ ×ˢ (univ : Set Velocity)) (Icc 0 τ) from fun _ h => h.1))
  have hh := ((continuousOn_const (c := firstPrice C a L 0)).mul
    (continuous_snd.sub (continuous_const (y := p.2))).norm.continuousOn).add
    (he.sub (continuousOn_const (c := u p.1 p.2))).abs
  have hm := (hh p hp).tendsto
  simp only [Function.comp_apply,sub_self,norm_zero,mul_zero,abs_zero,add_zero] at hm
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.norm_eq_abs]
  exact (abs_sub_le (u z.1 z.2) (u z.1 p.2) (u p.1 p.2)).trans
    (add_le_add (slice_lipschitz (hu.slice z.1 hz.1) z.2 p.2) le_rfl)

end Continuation

end FengWangKac.Boltzmann
