import FengWangKac.BoltzmannSeedWeightPhysical

/-! # A common bound for information and moments with the same initial exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

theorem initial_mono (S : Scheme b γ f) (h : moment (2*(i+6)) f ≤ N)
    (hj : n ≤ i) : moment (2*(n+6)) f ≤ N := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice 0 (le_refl (0:ℝ))
  rw [S.initial] at hf
  exact (Uniform.moment_le hf (by omega : 0 < 2*(i+6)) (by omega)).trans h

theorem control (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j k : ℕ) :
    ∃ i : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ P > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N →
      ∀ᶠ n in atTop, ∀ t ≥ δ, info j (S.path n t) ≤ P ∧
        ∀ m ≤ k, moment m (S.path n t) ≤ P := by
  obtain ⟨a,ha⟩ := paths h₀ hb j
  refine ⟨max a k,fun I hI δ hδ N => ?_⟩
  obtain ⟨P,hP,h⟩ := ha I hI δ hδ N
  obtain ⟨M,hM,hm⟩ := moments h₀ k I N
  refine ⟨P+M,by positivity,?_⟩
  intro γ f S hγ hi he hn
  filter_upwards [h S hγ hi he (initial_mono S hn (le_max_left _ _))] with n hx
  intro t ht
  have ht₀ := hδ.le.trans ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht₀
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  have hw := hm hp ⟨hγ.trans (exponent_range S.below n).1.le,(S.kinetic n).2⟩
    (S.gap n) (Scheme.square γ n) hu (by rwa [S.initial])
    (by rw [S.initial]; exact initial_mono S hn (le_max_right _ _)) t (right_mem_Icc.mpr ht₀)
  exact ⟨(hx t ht).trans (le_add_of_nonneg_right hM.le),
    fun m hm => (hw m hm).trans (le_add_of_nonneg_left hP.le)⟩

theorem subinterval (j : ℕ) (S : Scheme b γ f) (n : ℕ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hk : ∀ r ∈ Icc s t, PowerWeight.charge j
      (2*PowerWeight.price j (S.law n) (exponent γ n)) 3 (S.path n r) ≤ K) :
    info j (S.path n t) + (∫ r in s..t, PolynomialLimit.dissipation j S n r)/4 ≤
      info j (S.path n s) + K*(t-s) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hs.trans hst)
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hv := shifted_log hu (show s ∈ Icc (0:ℝ) t from ⟨hs,hst⟩)
  have hh := Retained.integrated j hv hb (S.kinetic n) hν (S.gap n) (Scheme.square γ n)
    (fun r hr => hk _ (add_time hr)) (right_mem_Icc.mpr hv.time)
  unfold translateTime at hh
  rw [intervalIntegral.integral_comp_add_left
    (fun r => Retained.diss j (S.law n) (exponent γ n) (S.path n r)),
    add_zero,add_sub_cancel] at hh
  exact hh

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
