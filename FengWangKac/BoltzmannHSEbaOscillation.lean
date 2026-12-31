import FengWangKac.BoltzmannHSEazGap

/-! # Interior oscillation of the cone probe -/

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

def Oscillation (f : Velocity → ℝ) (X C R δ : ℝ) : Prop :=
  ∀ r ∈ Ioc 0 R, ∀ x : Velocity, ‖x‖ ≤ X → ∀ y : Velocity, ‖y‖ ≤ X → ‖x-y‖ ≤ r →
    |sample (cone r) f x - sample (cone r) f y| ≤ C*r^(3+δ)

theorem gap_sample (hf : Density f) (hr : 0 < r) (x y : Velocity) :
    sample (gap r (y-x)) f x = sample (cone r) f x - sample (cone r) f y := by
  unfold sample
  rw [← integral_sub ((probe_cone hr).int hf x) ((probe_cone hr).int hf y)]
  exact integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [gap,sub_mul,show v-x-(y-x) = v-y by abel])

theorem Setup.oscillation (H₀ : Setup u ν₀ (X+1) t) (H₁ : Setup u ν₀ (X+1+1) t)
    (Δ : Layout ν₀) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), Oscillation (u t) X C R (Δ.δ/4) := by
  obtain ⟨C,hC,R,hR,hs⟩ := Δ.difference_bound H₀ H₁
  have hd := H₀.path.density _ H₀.time.le
  refine ⟨C,hC,R,hR,?_⟩
  intro r hr x hx y hy hxy
  have hh (x y : Velocity) (hx : ‖x‖ ≤ X) (he : ‖y-x‖ ≤ r) :
      sample (cone r) (u t) x - sample (cone r) (u t) y ≤ C*r^(3+Δ.δ/4) := by
    have h₀ := (at_height hd (probe_gap hr.1 he) H₀.high x).trans (hs _ hr _ he)
    rw [tapered,gate,loc_one (by linarith : ‖x‖ ≤ X+1-1),one_pow,one_mul,
      gap_sample hd hr.1] at h₀
    exact h₀
  exact abs_sub_le_iff.mpr ⟨hh x y hx (by rwa [norm_sub_rev]),hh y x hy hxy⟩

theorem oscillation_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) (Δ : Layout ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ C > (0:ℝ), ∃ R > (0:ℝ),
      Oscillation (u t) X C R (Δ.δ/4) := by
  filter_upwards [setup hl hb hu hγ (show 1 ≤ X+1 by linarith),
    setup hl hb hu hγ (show 1 ≤ X+1+1 by linarith)] with t ht ht'
  obtain ⟨H₀⟩ := ht
  obtain ⟨H₁⟩ := ht'
  exact H₀.oscillation H₁ Δ

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
