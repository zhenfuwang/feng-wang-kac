import FengWangKac.BoltzmannApproxCapsMixture
import FengWangKac.BoltzmannCapMassForward

/-! # Synchronizing scales for the two fixed angular laws -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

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
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

theorem common_power (hκ : 0 < κ) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo κ 3) :
    ∃ p : Powers κ ν₀ j, p.q = 1-(j-κ)/200 := by
  let a := (j-κ)/200
  let b := a*(3+j)/6
  let e := (a-b)*ν₀/10
  have ha : 0 < a := by unfold a; linarith [hj.1]
  have hj' := hκ.trans hj.1
  have ha' : a < 1/20 := by unfold a; linarith [hj.2]
  have hj₀ := mul_lt_mul_of_pos_left hj.2 ha
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < a := by unfold b; linarith
  have hr : 3*b - j*a = 3*(a-b) := by unfold b; ring
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hb') hν.1) (by norm_num)
  have he' : 10*e < a-b := by
    unfold e
    linarith [mul_lt_of_lt_one_right (sub_pos.mpr hb') hν.2]
  have hd : 3*e+b*ν₀ < a*ν₀ := by
    unfold e
    linarith [mul_lt_mul_of_pos_right hb' hν.1]
  have hd' := hd.trans (mul_lt_of_lt_one_right ha hν.2)
  have hg : j-κ = 200*a := by unfold a; ring
  refine ⟨⟨1-a,b,e,2*a,12*a,3*e+b*ν₀,⟨by linarith,by linarith⟩,hb,he,
    by linarith,by linarith,by linarith,by linarith,by linarith,rfl,
    by linarith,by linarith,by linarith,?_,by linarith⟩,rfl⟩
  linarith [mul_pos ha hν.1]

structure Estimates (b : Angular) (γ κ ν₀ j c₀ : ℝ) where
  orders : Powers κ ν₀ j
  G : ℝ
  c : ℝ
  C : ℝ
  positive : 0 < c
  upper : 0 < C
  angular : ν₀ ∈ Ioo (0:ℝ) 1
  singular : -(γ+ν₀) ≤ κ
  costs : Charges b ν₀ G
  frozen : Frozen.Estimate b ν₀ c₀ 128 c C
  step : orders.q = 1-(j-κ)/200

theorem estimates (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (he : -(γ+ν₀) ≤ κ) (hκ : 0 < κ) (hj : j ∈ Ioo κ 3) (hc : 0 < c₀) :
    Nonempty (Estimates b γ κ ν₀ j c₀) := by
  obtain ⟨p,hp⟩ := common_power hκ ⟨hb.exponent.1,hu⟩ hj
  obtain ⟨G,hG⟩ := charges hb hu
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.estimate hb hu hc (by norm_num : (1:ℝ) ≤ 128)
  exact ⟨⟨p,G,c,C,hc,hC,⟨hb.exponent.1,hu⟩,he,hG,hfr,hp⟩⟩

def Prepared (U₁ : Estimates b γ κ ν₀ j c₀) (P δ ρ : ℝ) :=
  Ready U₁.orders (nearCost γ U₁.G) U₁.C (P+1) (U₁.c/2) δ ρ

variable {U₁ : Estimates b γ κ ν₀ j c₀} {U₂ : Estimates (S.law 0) γ κ ν₁ j c₀}

theorem Estimates.prepared (U₁ : Estimates b γ κ ν₀ j c₀) (P : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Prepared U₁ P δ ρ :=
  U₁.orders.ready _ _ _ U₁.angular.1 (half_pos U₁.positive) hδ

theorem Prepared.decrease (hr : Prepared U₁ P δ ρ)
    (hi : Integrable (CapMass.test f x (a*ρ)) (full b γ').law)
    (hf : Density f) (hγ₀ : VerySoft γ) (hγ : VerySoft γ') (hgg : γ ≤ γ')
    (hκ : 0 < κ) (hj : κ < j) (ha : a ∈ Ioc (0:ℝ) 1)
    (hs : CapMass.Scales f a κ j (ρ^U₁.orders.q)) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hw : Control f κ a P ε n)
    (hε : ε ≤ 1) (hn : 0 < n) (hn' : j ≤ U₁.orders.η*n)
    (hz : a^κ * ρ^j ≤ sample (CapMass.cap (a*ρ)) f x) :
    CapMass.motion b γ' f x (a*ρ) +
      CapMass.factor U₁.orders a U₁.c ρ * sample (CapMass.cap (a*ρ)) f x ≤ 0 := by
  refine component U₁.orders hi hf U₁.costs hγ₀ hγ hgg (by linarith [U₁.singular])
    U₁.angular.2 hκ hj ha hr.1 hs hx hF U₁.positive U₁.upper U₁.frozen hw hε hn hn' hz ?_
  exact hr.2.1.trans (mul_le_mul_of_nonneg_right (by linarith [U₁.positive])
    (Real.rpow_nonneg hr.1.small.1.le _))

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
