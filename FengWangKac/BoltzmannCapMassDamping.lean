import FengWangKac.BoltzmannCapMassReturn

/-! # Strict decay whenever the peak reaches the target mass -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

theorem combined_drift (hi : Integrable (test f x (a*ρ)) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (he : κ = -(γ+ν₀))
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ R K A L Y)
    (hs : Scales f a κ j R) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hX : 1+‖x‖ ≤ Y) (hz : a^κ * ρ^j ≤ sample (cap (a*ρ)) f x) :
    (a*ρ)^ν₀ * motion b γ f x (a*ρ) + c/Y^3 * K^(-ν₀) * sample (cap (a*ρ)) f x ≤
      expense (nearCost γ G) C (total P j κ) κ j ν₀ ρ R K A L * sample (cap (a*ρ)) f x := by
  have hl := local_contact hi hf hb hγ he ha.1 hp (hs _ ⟨le_rfl,hp.previous.2⟩) hx
  have ht := far_contact hi hf hγ he hκ hj ha hp hs hx hF hc hC hfr hw hX hz
  rw [split_motion hi L,expense,mul_add,add_assoc,add_assoc
    (nearCost γ G * L^6 * (R^j/ρ^κ)),add_mul]
  exact add_le_add hl ht

variable {π₁ : Powers κ ν₀ j}

def loadAt (π₁ : Powers κ ν₀ j) (N C P ρ : ℝ) :=
  expense N C (total P j κ) κ j ν₀ ρ (ρ^π₁.q)
    (ρ^(-π₁.k)) (ρ^(-π₁.w)) (ρ^(-π₁.ℓ))

def factor (π₁ : Powers κ ν₀ j) (a c ρ : ℝ) :=
  c/2 * ρ^π₁.d / (a*ρ)^ν₀

theorem Powers.factor_pos (π₁ : Powers κ ν₀ j) (ha : 0 < a)
    (hc : 0 < c) (hρ : 0 < ρ) : 0 < factor π₁ a c ρ := by
  unfold factor
  positivity

theorem Powers.drift (π₁ : Powers κ ν₀ j)
    (hi : Integrable (test f x (a*ρ)) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (he : κ = -(γ+ν₀))
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ (ρ^π₁.q) (ρ^(-π₁.k))
      (ρ^(-π₁.w)) (ρ^(-π₁.ℓ)) (ρ^(-π₁.η)))
    (hs : Scales f a κ j (ρ^π₁.q)) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hε : ε ≤ 1) (hn : 0 < n) (hn' : j ≤ π₁.η*n)
    (hz : a^κ * ρ^j ≤ sample (cap (a*ρ)) f x)
    (hsmall : loadAt π₁ (nearCost γ G) C P ρ ≤ c/2*ρ^π₁.d) :
    motion b γ f x (a*ρ) + factor π₁ a c ρ * sample (cap (a*ρ)) f x ≤ 0 := by
  have hX := hw.location hf ha.1 hp.small hε hn hn' hz
  have hh := (combined_drift hi hf hb hγ he hκ hj ha hp hs hx hF hc hC hfr hw hX hz).trans
    (mul_le_mul_of_nonneg_right hsmall (cap_nonneg hf _ _))
  rw [π₁.damping hp.small.1] at hh
  have hρ := hp.small.1
  have ha' := ha.1
  apply le_of_mul_le_mul_left _ (show 0 < (a*ρ)^ν₀ by positivity)
  rw [mul_zero,mul_add,factor,← mul_assoc _ _ (sample _ _ _),
    mul_div_cancel₀ _ (by positivity : (a*ρ)^ν₀ ≠ 0)]
  linarith only [hh]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
