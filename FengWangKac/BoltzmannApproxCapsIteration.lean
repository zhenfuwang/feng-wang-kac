import FengWangKac.BoltzmannApproxCapsStep

/-! # A common waiting schedule down to arbitrarily small radii -/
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

theorem resolution (U₁ : Estimates b γ κ ν₀ j c₀)
    (U₂ : Estimates (S.law 0) γ κ ν₁ j c₀) (P : ℝ) (hδ : 0 < δ) :
    ∃ r₀ ∈ Ioc (0:ℝ) 1, ∀ ρ ∈ Ioc (0:ℝ) r₀,
      Prepared U₁ P δ ρ ∧ Prepared U₂ P δ ρ ∧ 2*ρ ≤ ρ^U₁.orders.q := by
  have he := ((Power.const 2).mul Power.linear).small (δ := U₁.orders.q)
    (by linarith [U₁.orders.radius.2])
  have hh := (U₁.prepared P hδ).and ((U₂.prepared P hδ).and he.unit)
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  exact ⟨min r 1,⟨lt_min hr zero_lt_one,min_le_right _ _⟩,
    fun _ hρ => h ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩⟩

theorem all_scales (hi : share S i ∈ Ioc (0:ℝ) (1/2))
    (hκ : 0 < κ) (hj : κ < j) (ha : a ∈ Ioc (0:ℝ) 1)
    (hF : ∀ t ≥ 0, LowerBall (S.path i t) c₀)
    (hn : 0 < n) (hn₁ : j ≤ U₁.orders.η*n) (hn₂ : j ≤ U₂.orders.η*n)
    (hδ : 0 < δ) (hT : 0 ≤ T-δ*a^ν₀)
    (hw : CapMass.Window (S.path i) T κ ν₀ a P δ ε n)
    (hr : r₀ ∈ Ioc (0:ℝ) 1) (hε : ε ≤ r₀^j)
    (hr' : ∀ ρ ∈ Ioc (0:ℝ) r₀,
      Prepared U₁ P δ ρ ∧ Prepared U₂ P δ ρ ∧ 2*ρ ≤ ρ^U₁.orders.q) :
    ∀ t ∈ Icc (T-δ*a^ν₀/2) T, ∀ ρ ∈ Ioc (0:ℝ) 1, Scale (S.path i t) a κ j ρ := by
  have hj' := hκ.trans hj
  have hε' := hε.trans (Real.rpow_le_one hr.1.le hr.2 hj'.le)

  let E := fun ρ => ∀ t ∈ Icc (CapMass.start T δ a ν₀ ρ) T, Scale (S.path i t) a κ j ρ
  have h : ∀ ρ ∈ Ioc (0:ℝ) 1, E ρ := by
    refine all_radii (q := U₁.orders.q) (fun ρ hρ => (hr' ρ hρ).2.2) ?_ ?_
    · intro ρ hρ t ht
      have hp : ρ ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans_le hρ.1,hρ.2⟩
      have hs := (start_bounds hδ ha.1 U₁.angular.1 T hp).1.trans ht.1
      exact (hw t ⟨hs,ht.2⟩).base (S.densities i (hT.trans hs)) ha.1 hp
        (hε.trans (Real.rpow_le_rpow hr.1.le hρ.1 hj'.le))
    intro ρ hρ ih t ht
    refine step hi hκ hj ha hF hn hn₁ hn₂ hδ hT hw hε'
      (hr' _ hρ).1 (hr' _ hρ).2.1 ht ?_
    intro z hz R hR
    refine ih R hR z ⟨?_,hz.2.trans ht.2⟩
    exact (earlier ha.1 hδ U₁.angular.1 (Real.rpow_pos_of_pos hρ.1 _) hR.1 T).trans hz.1
  intro t ht ρ hρ
  exact h ρ hρ t ⟨(start_bounds hδ ha.1 U₁.angular.1 T hρ).2.trans ht.1,ht.2⟩

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
