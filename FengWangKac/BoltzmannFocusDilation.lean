import FengWangKac.BoltzmannFocusTime

/-! # A localized comparison of two radii on the same terminal time slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

theorem step (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hslope : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hF : ∀ t ≥ 0, CapMass.LowerBall (u t) c₀)
    (hB : 0 ≤ B) (hp : 0 < P) (hP : 2*(1 + 8 * 48^n * B) ≤ P)
    (hd : 0 < δ) (hδ : Kato.fee γ ν₀ G H P * δ ≤ 1/2)
    (ht : δ*(R*r)^ν₀ ≤ T)
    (h : Budget (u T) (R*r) κ B)
    (hh : maximum n (Q*(R*r)) (R*r) y (u T) ≤ ε*(R*r)^κ) :
    maximum n (Q*r) r y (u T) ≤ ε*r^κ := by
  let s := T-δ*(R*r)^ν₀
  let d := rate c₀ l ν₀ Y
  have hd' : 0 < d := rate_pos hc hb.lower_pos hw.geometry.base _
  have hk' : 0 < κ := by linarith
  have hκ : κ ≤ 3 := by linarith [S.soft.1,hb.exponent.1]
  have hn' : 1 ≤ n := by omega
  have hK := zero_lt_one.trans_le hw.geometry.band
  have hR := zero_lt_one.trans hw.strict
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have ha := mul_pos hR hr
  have hε := hw.positive
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hst : s ≤ T := sub_le_self _ (by positivity)
  have h₁ : T-s = δ*(R*r)^ν₀ := sub_sub_cancel T _
  have hm : Kato.fee γ ν₀ G H P * (T-s) ≤ (R*r)^ν₀/2 := by
    rw [h₁,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg ha.le ν₀)).trans_eq (by ring)
  have hc' := backward hl hb hg hν hk hκ he h₀ hn hB hP ha hs hst hm h
  have h₂ := step_ae hl hb hg hν hk he hc hslope h₀ hn hw hr hu hq hy hF hp hs hst hm hc' hh
  have hsub : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  refine CapMass.wait_bound hst ((evolution_lip hl hq' hr hn' y).mono hsub)
    (fun t ht => evolution_bound hl hq' hr hn' (hsub ht) y)
    (by unfold speed; change 0 ≤ d/2*K^(-ν₀)/r^ν₀; positivity) (by positivity) h₂ ?_
  have h₃ := remote_bound (hl.density s hs) hq' hr hn' y
    (watch_remote (hl.density s hs) hr hw.geometry.radius hk' (hc' s ⟨le_rfl,hst⟩))
  have h₄ : speed d K ν₀ r*(T-s) = d/2*K^(-ν₀)*δ*R^ν₀ := by
    rw [h₁,speed,Real.mul_rpow hR.le hr.le]
    field_simp
  change exp (-(speed d K ν₀ r*(T-s))) * _ ≤ _
  rw [h₄]
  exact (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hw.initial (Real.rpow_nonneg hr.le _)))

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
