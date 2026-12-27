import FengWangKac.BoltzmannPacketTimeCost

/-! # Integrating the ordinary quotient against its own gain marginal -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

open Metric

theorem bounded_gain (hw : W.pair.Bounded L) (hu : ∀ v, ‖f v‖ ≤ B) (p : Pair) :
    averagedGain W f p ≤ L*B^2 := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  have hb : 0 ≤ B := (norm_nonneg _).trans (hu 0)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const (B^2)) ?_).trans ?_
  · filter_upwards with σ
    change ‖W (p,σ) * (f (outgoing p σ).1 * f (outgoing p σ).2)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),norm_mul,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hu _) (hu _) (norm_nonneg _) hb) (W.nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hw.bound p) (sq_nonneg _)

theorem quotient_row (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : Measurable f) (hu : ∀ v, ‖f v‖ ≤ B) (hR : 0 ≤ R) (hc : 0 < c)
    (hl : ∀ᵐ w : Velocity, ‖w‖ ≤ R → c ≤ f w) (v : Velocity) :
    Expected volume (fun w => gainQuotient W f R (v,w))
      ((closedBall (0:Velocity) R).indicator (fun _ => L*B^2/c) v) := by
  have hL := hw.nonneg
  have hn : 0 ≤ L*B^2/c := by positivity
  have hp := gainMarginal_nonneg W hf v
  by_cases hv : v ∈ closedBall (0:Velocity) R
  · rw [indicator_of_mem hv]
    rcases hp.eq_or_lt with h|h
    · simp only [gainQuotient,← h,zero_mul,div_zero,ite_self]
      exact ⟨integrable_zero _ _ _,by simpa using hn⟩
    have hi : Expected volume (fun w => averagedGain W f (v,w)) (gainMarginal W f v) :=
      ⟨Integrable.of_integral_ne_zero h.ne',le_rfl⟩
    have hs := hi.scale (div_nonneg hn h.le)
    refine (hs.trans (div_mul_cancel₀ _ h.ne').le).mono_ae
      ((measurable_gainQuotient W hm R).comp (measurable_const.prodMk measurable_id))
      (ae_of_all _ fun _ => gainQuotient_nonneg W hf _ _) ?_
    filter_upwards [hl] with w hw'
    have ha := averagedGain_nonneg W hf (v,w)
    rw [gainQuotient]
    split_ifs with he
    · have he' : averagedGain W f (v,w) ≤ L*B^2/c*f w :=
        (bounded_gain hw hu _).trans ((div_mul_cancel₀ _ hc.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hw' (energy_components hR he).2) hn))
      change averagedGain W f (v,w)^2 / (gainMarginal W f v*f w) ≤ _
      rw [div_le_iff₀ (mul_pos h (hf.pos w)),sq]
      refine (mul_le_mul_of_nonneg_left he' ha).trans_eq ?_
      field_simp
    exact mul_nonneg (div_nonneg hn h.le) ha
  have he (w : Velocity) : ¬energy (v,w) ≤ R^2 :=
    fun h => hv (mem_closedBall_zero_iff.mpr (energy_components hR h).1)
  simp only [gainQuotient,he,if_false,indicator_of_notMem hv]
  exact ⟨integrable_zero _ _ _,by simp⟩

end Packets

end FengWangKac.Boltzmann
