import FengWangKac.BoltzmannHSEciExchange

/-! # Continuity of the literal collision integral on interior velocity balls -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem exchange_int (hg : Patch g X M) (hx : ‖x‖ ≤ X)
    (hγ : VerySoft γ) (hs : FoldAngle s) :
    Integrable (exchange γ g x s) (spinLaw 0) := by
  have hm : Measurable (exchange γ g x s) :=
    (exchange_meas hg.measurable x γ).comp measurable_prodMk_left
  exact (absolute hg hx hγ hs).integrable.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem fixed_increment (hg : Patch g X M) (ht : Relaxation.TranslationBound g K)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hγ : VerySoft γ) (hd : ‖x-y‖ ≤ 1) (hs : FoldAngle s) :
    |fixed γ g x s - fixed γ g y s| ≤ √‖x-y‖ * |translatedFee γ M K s| := by
  rcases eq_or_ne x y with he|he
  · subst y; simp
  have hp := norm_sub_pos_iff.mpr he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
  rw [← mul_assoc,Real.mul_self_sqrt hp.le,fixed,fixed,← integral_sub
    (exchange_int hg hx hγ hs) (exchange_int hg hy hγ hs)]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sqrt_nonneg _)).trans ?_
  rw [← integral_const_mul]
  exact (exchange_expected hg ht hx hy hγ hd hs).le

theorem fixed_continuous (hg : Patch g X M) (ht : Relaxation.TranslationBound g K)
    (hγ : VerySoft γ) (hs : FoldAngle s) :
    ContinuousOn (fun x => fixed γ g x s) (ball 0 X) := by
  intro y hy
  have hh := ((continuousAt_id.sub (continuousAt_const (y := y))).norm.sqrt.tendsto.mul_const
    |translatedFee γ M K s|).mono_left (nhdsWithin_le_nhds (a := y) (s := ball 0 X))
  simp only [id_eq,sub_self,norm_zero,Real.sqrt_zero,zero_mul] at hh
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds y zero_lt_one)] with x hx hd
  rw [Real.dist_eq]
  rw [mem_ball,dist_zero_right] at hx hy
  rw [mem_ball,dist_eq_norm] at hd
  exact fixed_increment hg ht hx.le hy.le hγ hd.le hs

theorem continuous (hg : Patch g X M) (ht : Relaxation.TranslationBound g K)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1/2) :
    ContinuousOn (Boltzmann.Q (full b γ) g g) (ball 0 X) := by
  have hh (v : Velocity) (hv : v ∈ ball (0:Velocity) X) :
      ‖v‖ ≤ X := by rw [mem_ball,dist_zero_right] at hv; exact hv.le
  refine ContinuousOn.congr (f := fun v => ∫ s, fixed γ g v s ∂angleMeasure b)
    ?_ (fun v hv => (frame hg (hh v hv) hγ hb hu).2.2)
  refine continuousOn_of_dominated (F := fixed γ g)
    (fun v hv => (frame hg (hh v hv) hγ hb hu).2.1.aestronglyMeasurable)
    (fun v hv => ?_) ((root_int hb hu).const_mul (fee γ M))
    ((angleMeasure_range hb.folded).mono fun s hs => fixed_continuous hg ht hγ hs)
  filter_upwards [angleMeasure_range hb.folded] with s hs
  rw [Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans (absolute hg (hh v hv) hγ hs).le

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
