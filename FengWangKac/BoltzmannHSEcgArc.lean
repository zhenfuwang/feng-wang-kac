import FengWangKac.BoltzmannHSEcgSpin

/-! # First angular variation of the outgoing partner under finite Fisher information -/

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
open Fisher.Temporal

def turn (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (J : Spin) :=
  |f (mate v s J)-f (partner v J)| / (1 + |J.1|)

theorem turn_nonneg (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (J : Spin) :
    0 ≤ turn f v s J := by unfold turn; positivity

theorem turn_meas (hf : Measurable f) (v : Velocity) (s : ℝ) :
    Measurable (turn f v s) := by
  have hp := continuous_partner (continuous_const (y := v)) (continuous_id (X := Spin))
  have hk := continuous_kick (continuous_const (y := s)) (continuous_id (X := Spin))
  exact ((hf.comp (hp.sub hk).measurable).sub (hf.comp hp.measurable)).abs.div
    (measurable_const.add measurable_fst.abs)

theorem turn_arc (hf : LogSlice f c C a A L) (v : Velocity) (s : ℝ) (J : Spin) :
    turn f v s J ≤ ∫ r in uIoc 0 s, slope f (mate v r J) := by
  have hc : Continuous (fun r => mate v r J) :=
    continuous_const.sub (continuous_kick continuous_id continuous_const)
  have hp := (slope_continuous hf).comp hc
  rw [turn,div_le_iff₀ (by positivity),← integral_mul_const]
  have he : ∀ r, ∃ d, HasDerivAt (fun t => f (mate v t J)) d r ∧
      ‖d‖ ≤ slope f (mate v r J)*(1+|J.1|) := by
    intro r
    have hd := (LongTime.slice_c1 hf).differentiable le_rfl
    have hw := (hd (mate v r J)).hasFDerivAt.comp_hasDerivAt r
      ((kick_derivative J r).const_sub (partner v J))
    refine ⟨_,hw,((fderiv ℝ f _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    rw [norm_neg,norm_smul,spoke_norm,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [abs_nonneg J.1]
  have hh := fundamental (hp.mul continuous_const) he s
  simpa only [mate,show Boltzmann.kick 0 J = 0 by simp [Boltzmann.kick],sub_zero] using hh

theorem turn_expected (hf : LogSlice f c C a A L) (hi : Fisher.information f ≤ I)
    (v : Velocity) (hs : FoldAngle s) :
    Expected (spinLaw 0) (turn f v s) (8*(1+I)*s) := by
  have hm : Continuous (fun z : ℝ × Spin => slope f (mate v z.1 z.2)) :=
    (slope_continuous hf).comp ((continuous_partner continuous_const continuous_snd).sub
      (continuous_kick continuous_fst continuous_snd))
  have h₀ := slope_expected hf hi
  have hI := (integral_nonneg (slope_nonneg f)).trans h₀.le
  have hh : ∀ r ∈ uIcc 0 s, Expected (spinLaw 0) (fun J => slope f (mate v r J)) (8*(1+I)) := by
    rw [uIcc_of_le hs.1.le]
    intro r hr
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simpa only [mate,Boltzmann.kick,sub_self,smul_zero,sub_zero] using
        (partner_value h₀ (slope_continuous hf).measurable v).trans
          (show 1+I ≤ 8*(1+I) by linarith)
    exact mate_value ⟨he,hr.2.trans hs.2⟩ h₀ (slope_continuous hf).measurable hI v
  have he := Fisher.Temporal.interval (P := fun z => slope f (mate v z.1 z.2))
    hm.measurable (fun _ => slope_nonneg f _) hh
  rw [zero_sub,abs_neg,abs_of_pos hs.1] at he
  exact he.mono (turn_meas hf.continuous.measurable v s)
    (turn_nonneg f v s) (turn_arc hf v s)

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
