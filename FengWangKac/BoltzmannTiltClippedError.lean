import FengWangKac.BoltzmannTiltFrequencyGap
import FengWangKac.BoltzmannTiltCutControl

/-! # Transferring a likelihood estimate to all sufficiently fine cutoffs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem log_update_mono (hw : Clock W L) (hu : Clock W' L) (hf : PositiveDensity f)
    (ht : Test f) (hle : ∀ z, W' z ≤ W z) (hd : 0 ≤ δ) (p : Pair)
    (herr : W.pair.frequency p - W'.pair.frequency p ≤ δ*(L/2)) :
    log (updated W' L f p) - log (updated W L f p) ≤ δ := by
  have hp : 0 < updated W L f p := lt_of_lt_of_le (by norm_num) (updated_lower hw hf p)
  have hp' : 0 < updated W' L f p := lt_of_lt_of_le (by norm_num) (updated_lower hu hf p)
  have hg := integral_mono (gain_finite hu ht p) (gain_finite hw ht p)
    (fun σ => mul_le_mul_of_nonneg_right (hle (p,σ))
      (show 0 ≤ gainRatio f (p,σ) from (div_pos (product_pos hf _) (product_pos hf _)).le))
  rw [updated_gain hu hf,updated_gain hw hf] at hg
  rw [← log_div hp'.ne' hp.ne']
  refine (log_le_sub_one_of_pos (div_pos hp' hp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  refine le_of_mul_le_mul_left ?_ hw.positive
  have h := mul_le_mul_of_nonneg_left (updated_lower hw hf p) (mul_nonneg hd hw.positive.le)
  linarith only [h,herr,hg]

theorem log_cutoff (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ)
    (hf : PositiveDensity f) (ht : Test f) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Pair,
      log (updated (clipped b₀ γ ε) (rateClock b₀) f p) -
        log (updated (retained b₀ γ) (rateClock b₀) f p) ≤ δ := by
  have h := retained_clock hb hγ
  have hp := mul_pos hd (half_pos h.positive)
  filter_upwards [(lostFrequency_limit hb).eventually (gt_mem_nhds hp),self_mem_nhdsWithin]
    with ε he hε
  exact fun p => log_update_mono h (clipped_clock hb hγ ε) hf ht (clipped_le _ _ _) hd.le p
    ((frequency_gap hb hγ hε p).trans (le_of_lt he))

theorem cut_control (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ)
    (ha : Approx (retained b₀ γ) (rateClock b₀) f Q (tailError R B ε) K)
    (hd : 0 < δ) :
    CutControl b₀ γ f Q (rateClock b₀) R B (ε+δ) K := by
  filter_upwards [eventually_good_cut hb.folded,log_cutoff hb hγ ha.density ha.input hd]
    with ρ hρ he
  have hu := hρ.part hγ
  have hj := remainder_part hu (retained_axial b₀ γ)
  refine ⟨clipped b₀ γ ρ,_,_,split_rate _ _,?_,hj,remainder_small hγ hu.dominated⟩
  refine ⟨ha.toLaw,clipped_clock hb hγ ρ,ha.input,ha.positive,ha.cost,ha.cap,
    tailError_invariant _ _ _,fun p => ?_⟩
  have hh := ha.error p
  unfold tailError at hh ⊢
  linarith only [he p,hh]

end Tilt

end Matching

end FengWangKac.Boltzmann
