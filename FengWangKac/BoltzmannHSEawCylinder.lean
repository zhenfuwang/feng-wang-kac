import FengWangKac.BoltzmannHSEawArithmetic

/-! # Propagation from a larger backward cylinder -/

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

def Cylinder (u : ℝ → Velocity → ℝ) (X ν₀ α t k r M : ℝ) :=
  ∀ a ∈ Icc 0 t, t-k*r^ν₀ ≤ a → mass X u r a ≤ M*r^α

namespace Setup

variable {H₀ : Setup u ν₀ X t}

theorem Choice.propagate (h : H₀.Choice α K k R) (hα : α ∈ Ioo (0:ℝ) 3)
    (hr : r ∈ Ioc 0 R) (hB : H₀.B ≤ M) (hD : 4*H₀.levy k ≤ M)
    (hi : Cylinder u X ν₀ α t k (8*K*r) M) :
    Cylinder u X ν₀ α t k r M := by
  obtain ⟨A,L,η,ε,hη,hs,hw,he⟩ := h.step r hr
  have hp := hr.1
  have hu := hr.2.trans h.small
  have hK := h.broad
  have hk := h.window
  have hM : 0 ≤ M := zero_le_one.trans (H₀.size.trans hB)
  have hd : 2*k*r^ν₀ ≤ k*(8*K*r)^ν₀ := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 8*K) hp.le]
    linarith only [mul_le_mul_of_nonneg_right h.scale (show 0 ≤ k*r^ν₀ by positivity)]
  have hm (a) (ha : a ∈ Icc (t-2*k*r^ν₀) t) : mass X u (8*K*r) a ≤ M*(8*K*r)^α :=
    hi a ⟨hw.starts.trans ha.1,ha.2⟩ (le_trans (sub_le_sub_left hd t) ha.1)
  have hr' := reserve_power' H₀.size hp hu ⟨hα.1,hα.2.le⟩ hB
    (by nlinarith : r ≤ 8*K*r)
  intro a ha haa
  exact (H₀.contact hs Kind.single hη hw hr' hm ⟨haa,ha.2⟩).trans
    (power_step (by positivity) hp hu (by linarith [hα.2,H₀.power_pos]) hM he hD)

theorem Choice.base (h : H₀.Choice α K k R) (hα : 0 < α) (hr : R ≤ r)
    (hM : (R^α)⁻¹ ≤ M) :
    Cylinder u X ν₀ α t k r M := by
  intro a ha _
  exact (height_unit (H₀.path.density a ha.1) (probe_cone (h.large.trans_le hr))
    H₀.high).trans (base_power h.large hr hα hM)

end Setup

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
