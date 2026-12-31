import FengWangKac.BoltzmannHSEcjAgreement

/-! # Classical evolution with absolutely convergent collision integrals on regular cylinders -/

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
/-- A single Borel version, defined separately on every time slice, solves the
literal collision equation on every regular cylinder. Absolute integrability
is over the full product of partner velocity and scattering direction at each
individual incoming velocity. The open set of times depends on the chosen
velocity compact. -/
theorem classical (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    let η := 1/2-ν₀
    ∃ g : ℝ → Velocity → ℝ,
      (∀ a ≥ (0:ℝ), g a =ᵐ[volume] u a ∧ Density (g a)) ∧
      let q := fun a => Boltzmann.Q (full b γ) (g a) (g a)
      ∀ X ≥ (0:ℝ), ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioi 0 ∧
        (∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), a ∈ U) ∧
        ∀ a ∈ U, ∃ s τ : ℝ, a ∈ Ioo s τ ∧ ∃ m > (0:ℝ), ∃ K ≥ (1:ℝ),
          (∀ z ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → g z x ∈ Icc m K ∧ |q z x| ≤ K) ∧
          (∀ z ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → Absolute b γ (g z) x ∧
            HasDerivAt (fun c => g c x) (q z x) z) ∧
          ∀ z ∈ Ioo s τ, ∀ c ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
            |g z x-g c y| ≤ K * (‖x-y‖^((1:ℝ)/2) + |z-c|) ∧
            |q z x-q c y| ≤ K * max (‖x-y‖^η) (|z-c|^((1-ν₀)*η/(3+η))) := by
  intro η
  refine ⟨fun a => version (u a), fun a ha => ⟨version_ae (hl.density a ha),
    version_density (hl.density a ha)⟩,?_⟩
  intro q X hX
  refine ⟨RegularTimes u (X+7) (1/2),regular_open _ _ _,regular_pos _ _ _,
    half_ae hl hb hu hγ (by linarith : 0 ≤ X+7),?_⟩
  rintro a ⟨s,τ,hs,ha,C,hC,hp⟩
  obtain ⟨m,hm,K,hK,he⟩ := cylinder hl hb hu hγ hX hs (hs.trans (ha.1.trans ha.2).le)
    ⟨hu,le_rfl⟩ hp hC
  have hg (z) (hz : z ∈ Ioo s τ) :
      Controlled (value (u z)) (X+1+2+4) C (1/2) := by
    rw [show X+1+2+4 = X+7 by ring]
    exact control_of_parabolic hp le_rfl (zero_le_one.trans hC) (Ioo_subset_Icc_self hz)
  have h₁ (z) (hz : z ∈ Ioo s τ) (x) (hx : ‖x‖ ≤ X) :
      version (u z) x = value (u z) x :=
    at_regular (hl.density z (hs.trans hz.1.le)) (hg z hz) (zero_le_one.trans hC)
      (by norm_num) (by linarith)
  have h₂ (z) (hz : z ∈ Ioo s τ) (x) (hx : ‖x‖ ≤ X) :
      Absolute b γ (version (u z)) x ∧ q z x = value (flux b γ (u z)) x := by
    have hh := agreement hl (hs.trans hz.1.le) hb hu (hg z hz) hC
      (show ‖x‖ < X+1 by linarith)
    exact ⟨hh.1,hh.2.symm⟩
  refine ⟨s,τ,ha,m,hm,K,hK,?_,?_,?_⟩
  · intro z hz x hx
    simp only [h₁ z hz x hx,(h₂ z hz x hx).2]
    exact he.bounds z hz x hx
  · intro z hz x hx
    refine ⟨(h₂ z hz x hx).1,?_⟩
    rw [(h₂ z hz x hx).2]
    exact (he.time z hz x hx).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using h₁ t ht x hx)
  intro z hz c hc x hx y hy
  simp only [h₁ z hz x hx,h₁ c hc y hy,(h₂ z hz x hx).2,(h₂ c hc y hy).2]
  exact he.continuity z hz c hc x hx y hy

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
