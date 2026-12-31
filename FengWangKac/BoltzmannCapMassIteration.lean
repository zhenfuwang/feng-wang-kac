import FengWangKac.BoltzmannCapMassStage

/-! # An iteration on all radii with a common terminal interval -/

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

theorem all_radii {E : ℝ → Prop}
    (hs : ∀ ρ ∈ Ioc (0:ℝ) r₀, 2*ρ ≤ ρ^q)
    (hb : ∀ ρ ∈ Icc r₀ 1, E ρ)
    (hi : ∀ ρ ∈ Ioc (0:ℝ) r₀, (∀ R ∈ Icc (ρ^q) 1, E R) → E ρ) :
    ∀ ρ ∈ Ioc (0:ℝ) 1, E ρ := by
  have h (n : ℕ) : ∀ ρ ∈ Ioc (0:ℝ) 1, r₀ ≤ 2^n*ρ → E ρ := by
    induction n with
    | zero =>
      intro ρ hρ hh
      rw [pow_zero,one_mul] at hh
      exact hb ρ ⟨hh,hρ.2⟩
    | succ n ih =>
      intro ρ hρ hh
      rcases le_total r₀ ρ with hl|hl
      · exact hb ρ ⟨hl,hρ.2⟩
      apply hi ρ ⟨hρ.1,hl⟩
      intro R hR
      refine ih R ⟨(Real.rpow_pos_of_pos hρ.1 _).trans_le hR.1,hR.2⟩ (hh.trans ?_)
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hs ρ ⟨hρ.1,hl⟩).trans hR.1) (by positivity)
  intro ρ hρ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r₀/ρ) (by norm_num : (1:ℝ) < 2)
  exact h n ρ hρ ((div_lt_iff₀ hρ.1).mp hn).le

theorem earlier (ha : 0 < a) (hδ : 0 < δ) (hν : 0 < ν₀)
    (hρ : 0 < ρ) (hR : ρ ≤ R) (T : ℝ) :
    start T δ a ν₀ R ≤ start T δ a ν₀ ρ := by
  have he := Real.rpow_le_rpow hρ.le hR hν.le
  unfold start
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ δ*a^ν₀ by positivity)]

variable {π₁ : Powers κ ν₀ j}

theorem threshold (π₁ : Powers κ ν₀ j) (hν : 0 < ν₀) (hc : 0 < c)
    (hδ : 0 < δ) (N C P : ℝ) :
    ∃ r₀ ∈ Ioc (0:ℝ) 1, ∀ ρ ∈ Ioc (0:ℝ) r₀,
      Ready π₁ N C P c δ ρ ∧ 2*ρ ≤ ρ^π₁.q := by
  have he := ((Power.const 2).mul Power.linear).small (δ := π₁.q)
    (by linarith [π₁.radius.2])
  have hh := (π₁.ready N C P hν hc hδ).and he.unit
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  exact ⟨min r 1,⟨lt_min hr zero_lt_one,min_le_right _ _⟩,
    fun _ hρ => h ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
