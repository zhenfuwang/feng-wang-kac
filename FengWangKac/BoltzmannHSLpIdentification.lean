import FengWangKac.BoltzmannHSLpStability
import FengWangKac.BoltzmannHSLlGlobal

/-! # Identification of every limit with a regular path on the interval of regularity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem ae_of_distance_zero (hf : Integrable f) (hg : Integrable g)
    (h : velocityL1 f g ≤ 0) : f =ᵐ[volume] g := by
  have he := (integral_eq_zero_iff_of_nonneg (fun v => abs_nonneg (f v - g v))
    (hf.sub' hg).abs).mp (le_antisymm h (velocityL1_nonneg _ _))
  filter_upwards [he] with v hv
  exact sub_eq_zero.mp (abs_eq_zero.mp hv)

theorem distance_zero_of_ae (he : f =ᵐ[volume] g) : velocityL1 f g = 0 := by
  rw [velocityL1,← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [he] with v hv
  simp only [hv,sub_self,abs_zero]

theorem continuous_le_of_ae (hf : Continuous f) (h : ∀ᵐ v ∂volume, f v ≤ M)
    (v : Velocity) : f v ≤ M := by
  have he : (fun v => max (f v) M) =ᵐ[volume] (fun _ => M) :=
    h.mono fun _ hv => max_eq_right hv
  exact max_eq_right_iff.mp (congrFun
    (Measure.eq_of_ae_eq he (hf.max continuous_const) continuous_const) v)

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem identification (hs : 0 ≤ s) (hq : Path b γ q T M)
    (he : u s =ᵐ[volume] q 0) (ht : t ∈ Icc 0 T) : u (s+t) =ᵐ[volume] q t := by
  have hh := h.stability hs hq ht
  rw [distance_zero_of_ae he,zero_mul] at hh
  exact ae_of_distance_zero (h.density _ (add_nonneg hs ht.1)).integrable (hq.integrable ht) hh

theorem agreement (hq : LogSolution b γ q T c C a A L)
    (hi : q 0 = f) (ht : t ∈ Icc 0 T) : u t =ᵐ[volume] q t := by
  simpa only [zero_add] using h.identification (le_refl 0)
    (regular_path hq S.base.folded S.soft) (by rw [h.initial,hi]) ht

theorem transfer (hq : LogSolution b γ q T c C a A L)
    (hi : q 0 = f) (ht : t ∈ Icc 0 T) (hu : ∀ᵐ v ∂volume, u t v ≤ M) :
    ∀ v, q t v ≤ M := by
  refine continuous_le_of_ae (hq.slice _ ht).continuous ?_
  filter_upwards [h.agreement hq hi ht,hu] with v hv hw
  exact hv.symm.trans_le hw

theorem strong_initial (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ q c K r B, q 0 = f ∧ LogSolution b γ q τ c K r (L+1) B ∧
      Classical b γ q τ ∧ VerySoftRates b γ q τ K r (L+1) ∧
      ∀ t ∈ Icc 0 τ, u t =ᵐ[volume] q t := by
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,_⟩ := datum_stopped hf hb S.soft (lt_add_one C) hT
  exact ⟨τ,hτ,q,c,K,r,B,hi,hq,ClassicalUpgrade.Third.classical hq S.soft hb hτ.1,
    hq.all_rates S.soft hb,fun _ => h.agreement hq hi⟩

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
