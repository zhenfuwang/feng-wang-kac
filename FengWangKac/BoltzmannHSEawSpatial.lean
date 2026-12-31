import FengWangKac.BoltzmannHSEawGrowth

/-! # Strict local mass bounds in backward fractional parabolic neighborhoods -/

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

def Spatial (u : ℝ → Velocity → ℝ) (X ν₀ α t M : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ a ∈ Icc 0 t, t-r^ν₀ ≤ a →
    ∀ x, ‖x‖ ≤ X → (∫ v in closedBall x r, u a v) ≤ M*r^α

theorem Growth.spatial (hg : Growth u (X+1) ν₀ α t M) (hl : S.Limit φ u)
    (hX : 0 ≤ X) (hν : 0 < ν₀) : Spatial u X ν₀ α t (2*M*2^α) := by
  intro r hr a ha haa x hx
  have he := Real.rpow_le_rpow hr.le (by linarith : r ≤ 2*r) hν.le
  have hh := hg _ (by positivity : 0 < 2*r) a ha ((sub_le_sub_left he t).trans haa)
  refine (height_ball (hl.density a ha.1) hr (by linarith : 1 ≤ X+1)
    (by linarith : ‖x‖ ≤ X+1-1)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  exact le_of_eq (by ring)

theorem Spatial.normalized (hg : Spatial u X ν₀ α t M) (hX : 0 ≤ X)
    (hr : 0 < r) (ha : a ∈ Icc 0 t) (haa : t-r^ν₀ ≤ a) (P : ℝ) :
    envelope X P r (u a) ≤ M*r^(α-P) := by
  refine sup_le hX fun x hx => le_trans (mul_le_mul_of_nonneg_left
    (hg _ hr a ha haa x hx) (show 0 ≤ r^(-P) by positivity)) ?_
  rw [sub_eq_add_neg,Real.rpow_add hr]
  exact le_of_eq (by ring)

theorem Setup.spatial (H₀ : Setup u ν₀ (X+1) t)
    (hα : α ∈ Ioo (0:ℝ) 3) :
    ∃ M > (0:ℝ), Spatial u X ν₀ α t M := by
  obtain ⟨M,hM,hg⟩ := H₀.growth hα 1
  exact ⟨_,by positivity,hg.spatial H₀.path (by linarith [H₀.high]) H₀.power_pos⟩

theorem spatial_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ α ∈ Ioo (0:ℝ) 3,
      ∃ M > (0:ℝ), Spatial u X ν₀ α t M := by
  filter_upwards [setup hl hb hu hγ (show 1 ≤ X+1 by linarith)] with t ht
  obtain ⟨H₀⟩ := ht
  exact fun _ hα => H₀.spatial hα

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
