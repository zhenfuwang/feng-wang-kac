import FengWangKac.BoltzmannUniformRows

/-! # A hit estimate for every bounded restriction of the full collision kernel -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

open Packets

theorem Clock.flux_integrable (h : Clock W L) (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1)
    (p : Pair) : Integrable (fun σ => W (p,σ)*weakFlux ψ p σ) surface := by
  have hg : Measurable (Boltzmann.pairSum ψ) := (hm.comp measurable_fst).add (hm.comp measurable_snd)
  have hb (q : Pair) : ‖Boltzmann.pairSum ψ q‖ ≤ 1+1 :=
    (norm_add_le _ _).trans (add_le_add (hu _) (hu _))
  have hi : Integrable (fun σ => W (p,σ)) surface := h.bounded.integrable p
  simp_rw [weakFlux,mul_sub]
  exact (h.gain_integrable hg hb p).sub (hi.mul_const _)

theorem dominated_hit (hb : b.Folded) (hr : 0 < R) (hd : ∀ z, W z ≤ full b γ z)
    (hs : s ∈ locations R) (ht : t ∈ locations R) (hv : Near R s v) (hw : Near R t w)
    (hh : H₁ ⊆ separated (7*R/10)) (hψ : Packets.UnitTest ψ H₁) (σ : Direction) :
    W ((v,w),σ)*weakFlux ψ (v,w) σ ≤ speed (v,w)^γ * (2*hitRate b (v,w) H₁ σ) := by
  have hn : 0 ≤ hitRate b (v,w) H₁ σ := Set.indicator_nonneg (fun _ _ => b.nonneg _) _
  have hp := Real.rpow_nonneg (speed_nonneg (v,w)) γ
  have hh' := mul_nonneg hp (mul_nonneg zero_le_two hn)
  by_cases hf : weakFlux ψ (v,w) σ ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (W.nonneg _) hf).trans hh'
  refine (mul_le_mul_of_nonneg_right (hd _) (not_le.mp hf).le).trans ?_
  by_cases hx : speed (v,w) = 0
  · rw [show full b γ ((v,w),σ) = 0 by simp [full,isotropic,hx],zero_mul]
    exact hh'
  rw [full_eq hx,mul_assoc]
  exact mul_le_mul_of_nonneg_left (flux_hit hb hr hs ht hv hw hh hψ σ) hp

theorem Clock.response (h : Clock W L) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hd : ∀ z, W z ≤ full b γ z) (hr : 0 < R) (hh : H₁ ⊆ separated (7*R/10))
    (hs : MeasurableSet H₁) (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1)
    (hψ : Packets.UnitTest ψ H₁) : Response (above (both W ψ)) R γ b H₁ := by
  refine ⟨above_meas (both_meas W hm),fun _ => le_max_right _ _,
    fun p => by rw [above,above,both_swap],hh,?_⟩
  intro s hs' t ht v w hv hw
  have hp := Real.rpow_nonneg (speed_nonneg (v,w)) γ
  apply max_le _ (mul_nonneg hp measureReal_nonneg)
  have hi := ((hitRate_integrable hb (v,w) hs).const_mul 2).const_mul (speed (v,w)^γ)
  have he := integral_mono (h.flux_integrable hm hu (v,w)) hi
    (dominated_hit hb.folded hr hd hs' ht hv hw hh hψ)
  rw [integral_const_mul,integral_const_mul,hitRate_integral _ _ hs] at he
  rw [h.both_eq hm hu]
  linarith only [he]

end Uniformization

end FengWangKac.Boltzmann
