import FengWangKac.BoltzmannApproxCapsPeak
import FengWangKac.BoltzmannApproxCapsDecay

/-! # Descent from one controlled scale to a finer scale -/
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

variable {U₁ : Estimates b γ κ ν₀ j c₀} {U₂ : Estimates (S.law 0) γ κ ν₁ j c₀}

theorem step (hi : share S i ∈ Ioc (0:ℝ) (1/2))
    (hκ : 0 < κ) (hj : κ < j) (ha : a ∈ Ioc (0:ℝ) 1)
    (hF : ∀ t ≥ 0, LowerBall (S.path i t) c₀)
    (hn : 0 < n) (hn₁ : j ≤ U₁.orders.η*n) (hn₂ : j ≤ U₂.orders.η*n)
    (hδ : 0 < δ) (hT : 0 ≤ T-δ*a^ν₀)
    (hw : CapMass.Window (S.path i) T κ ν₀ a P δ ε n)
    (hε : ε ≤ 1) (hr₁ : Prepared U₁ P δ ρ) (hr₂ : Prepared U₂ P δ ρ)
    (ht : t ∈ Icc (CapMass.start T δ a ν₀ ρ) T)
    (hs : ∀ z ∈ Icc (CapMass.start T δ a ν₀ (ρ^U₁.orders.q)) t,
      CapMass.Scales (S.path i z) a κ j (ρ^U₁.orders.q)) :
    Scale (S.path i t) a κ j ρ := by
  let R := ρ^U₁.orders.q
  let s := CapMass.start T δ a ν₀ R
  have hρ := hr₁.1.small
  have ha' := ha.1
  have hρ' := hρ.1
  have hR : R ∈ Ioc (0:ℝ) 1 := ⟨hρ.1.trans_le hr₁.1.previous.1,hr₁.1.previous.2⟩
  have h₀ : T-δ*a^ν₀ ≤ s := (start_bounds hδ ha.1 U₁.angular.1 T hR).1
  have hst : s ≤ t := by
    refine le_trans ?_ ht.1
    have hd := Real.rpow_le_rpow hρ.1.le hr₁.1.previous.1 U₁.angular.1.le
    unfold s CapMass.start R
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ δ*a^ν₀ by positivity)]
  have h₁ := hT.trans h₀
  have h₂ : Icc s t ⊆ Ici 0 := fun z h => h₁.trans h.1
  have h₃ : Ioc s t ⊆ Ioi 0 := fun z h => h₁.trans_lt h.1
  have hp := mul_pos ha.1 hρ.1
  have hu := mul_le_one₀ ha.2 hρ.1.le hρ.2
  have hstart : CapMass.path (S.path i) (a*ρ) s ≤ a^κ := by
    have hw' := hw s ⟨h₀,hst.trans ht.2⟩
    have hh := hw'.base (S.densities i h₁) ha.1 hρ (hε.trans_eq (Real.rpow_zero ρ).symm)
    rwa [Scale,Real.rpow_zero,mul_one] at hh
  refine wait_bound (Y := CapMass.path (S.path i) (a*ρ)) (s := s) (t := t) hst ((curve_lip S i hp hu).mono h₂)
    (fun z h => (abs_of_nonneg (curve_nonneg S i hp hu (h₂ h))).trans_le (curve_le S i hp hu (h₂ h)))
    (U₁.orders.factor_pos ha.1 (half_pos U₁.positive) hρ.1).le (by positivity : 0 ≤ a^κ*ρ^j) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono h₃ le_rfl) (curve_ae S i hp hu)] with z hz hg
    obtain ⟨x,hx,hx'⟩ := hg
    have hz' := h₁.trans hz.1.le
    rw [hx',CapMass.path,hx.eq]
    exact fun hh => decrease hi hκ hj ha hr₁ hr₂ hz' (hs _ ⟨hz.1.le,hz.2⟩) hx (hF _ hz')
      (hw z ⟨h₀.trans hz.1.le,hz.2.trans ht.2⟩) hε hn hn₁ hn₂ hh
  · rw [mul_comm (a^κ)]
    exact mul_le_mul (hr₁.attenuation (half_pos U₁.positive) ha.1 hδ ht.1) hstart
      (curve_nonneg S i hp hu h₁) (by positivity)

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
