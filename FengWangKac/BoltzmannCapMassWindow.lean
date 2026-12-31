import FengWangKac.BoltzmannCapMassBackward

/-! # A local potential estimate on a finite interval of radii -/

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

/-- Only the radii between the cutoff and the outer ball enter this estimate. -/
theorem finite_potential (hf : Density f) (hκ : 0 < κ) (hj : κ < j) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : r ≤ a)
    (hg : ∀ s ∈ Icc r a, (∫ v in closedBall x s, f v) ≤ C*s^j) :
    Expected (volume.restrict (closedBall x a)) (cut f x κ r) (invCost C j κ * a^(j-κ)) := by
  have hi := cut_int hf hκ hr x
  have low (s : ℝ) (hs : s ∈ Icc r a) (hs' : s/2 ≤ r) :
      (∫ v in closedBall x s, cut f x κ r v) ≤ invCost C j κ*s^(j-κ) := by
    have hp := hr.trans_le hs.1
    rw [← invCost_step hj hp]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (invCost_nn hC hj) (by positivity)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg s hs) (by positivity))
    rw [← integral_const_mul]
    exact integral_mono hi.integrableOn (hf.integrable.integrableOn.const_mul _)
      fun v => cut_inside hf hκ (half_pos hp) (le_max_of_le_left hs')
  have aux (n : ℕ) : ∀ s ∈ Icc r a, s ≤ 2^n*r →
      (∫ v in closedBall x s, cut f x κ r v) ≤ invCost C j κ*s^(j-κ) := by
    induction n with
    | zero =>
      intro s hs hn
      rw [pow_zero,one_mul] at hn
      exact low s hs (by linarith)
    | succ n ih =>
      intro s hs hn
      have hp := hr.trans_le hs.1
      rcases le_total (s/2) r with h|h
      · exact low s hs h
      rw [← invCost_step hj hp]
      refine (cut_shell hf hκ hr hp x).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hg s hs) (by positivity))
          (ih _ ⟨h,(half_lt_self hp).le.trans hs.2⟩ ?_))
      rw [pow_succ] at hn
      linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a/r) (by norm_num : (1:ℝ) < 2)
  exact ⟨hi.integrableOn,aux n a ⟨ha,le_rfl⟩ ((div_lt_iff₀ hr).mp hn).le⟩

theorem extend_potential (hf : Density f) (hκ : 0 < κ) (hj : κ < j) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : r ≤ a) (hR : r ≤ R)
    (hg : ∀ s ∈ Icc r a, (∫ v in closedBall x s, f v) ≤ C*s^j)
    (he : Expected volume (outer f x κ a) P) :
    Expected volume (outer f x κ R) (P + invCost C j κ * a^(j-κ)) := by
  have hi := finite_potential hf hκ hj hC hr ha hg
  have he' : Expected volume ((closedBall x a).indicator (cut f x κ r))
      (invCost C j κ*a^(j-κ)) :=
    ⟨integrable_indicator_iff measurableSet_closedBall |>.mpr hi.integrable,
      by rw [integral_indicator measurableSet_closedBall]; exact hi.le⟩
  refine (he.add he').mono ((LocalMass.Interior.kernel_meas hf x κ).indicator measurableSet_closedBall.compl)
    (outer_nonneg hf x κ R) fun v => ?_
  have hn : 0 ≤ (closedBall x a).indicator (cut f x κ r) v :=
    indicator_nonneg (fun _ _ => cut_nn hf _ _ _ _) v
  by_cases hv : v ∈ (closedBall x R)ᶜ
  · rw [outer,indicator_of_mem hv]
    by_cases hw : v ∈ closedBall x a
    · refine le_add_of_nonneg_of_le (outer_nonneg hf x κ a v) ?_
      have hl : R < ‖v-x‖ := by simpa [mem_closedBall,dist_eq_norm] using hv
      rw [indicator_of_mem hw,LocalMass.Interior.cut,max_eq_right (hR.trans hl.le)]
      rfl
    exact le_add_of_le_of_nonneg (indicator_of_mem (show v ∈ (closedBall x a)ᶜ from hw)
      (LocalMass.Interior.kernel f x κ)).symm.le hn
  rw [outer,indicator_of_notMem hv]
  exact add_nonneg (outer_nonneg hf x κ a v) hn

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
