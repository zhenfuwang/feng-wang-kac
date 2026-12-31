import FengWangKac.BoltzmannFocusSum

/-! # Uniform local vanishing from a critical budget on a single time slice -/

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

theorem Parameters.small_scale
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (hν : 0 < ν₀) (hd : 0 < δ) (hτ : δ ≤ τ) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) r₀, 16*L*r ≤ 1 ∧ Q*(R*r) ≤ 1 ∧ δ*(R*r)^ν₀ ≤ τ := by
  have hR := zero_lt_one.trans hw.strict
  have hQ := hw.geometry.wide
  have hQ' := zero_lt_one.trans_le hQ
  have hL : 0 < L := by linarith [hw.geometry.cover]
  refine ⟨min (1/(16*L)) (1/(Q*R)),by positivity,fun r hr => ?_⟩
  have ha : 16*L*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hr.2.trans (min_le_left _ _))
  have hb : Q*(R*r) ≤ 1 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hr.2.trans (min_le_right _ _))
  have hh := (le_mul_of_one_le_left (mul_pos hR hr.1).le hQ).trans hb
  exact ⟨ha,hb,(mul_le_of_le_one_right hd.le
    (Real.rpow_le_one (mul_pos hR hr.1).le hh hν.le)).trans hτ⟩

/-- The threshold is independent of the chosen time above a positive lower
bound. Only the potential truncated at the very radius under test is used. -/
theorem interior (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hτ : 0 < τ) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (he₀ : 0 < ε₀) :
    ∃ a > (0:ℝ), ∀ t ≥ τ, ∀ r ∈ Ioc (0:ℝ) a, Budget (u t) r κ B →
      ∀ y, ‖y‖ ≤ X → sample (CapMass.cap r) (u t) y ≤ ε₀*r^κ := by
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ < 3 := by linarith [S.soft.1]
  obtain ⟨w₀⟩ := indices (show κ ∈ Ico (2:ℝ) 3 from ⟨hk,hu⟩) hν
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν'
  obtain ⟨c₀,hc,hF⟩ := CapMass.positive_ball hl hb
  obtain ⟨H,h₀⟩ := tilt w₀.n
  obtain ⟨C,hs⟩ := slope_exists w₀.n
  let P := 2*(1+8*48^w₀.n*B)
  have hp : 0 < P := by unfold P; positivity
  let F := Kato.fee γ ν₀ G H P
  have hf : 0 ≤ F := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) hp.le ν₀
  let δ := min τ (1/(2*(F+1)))
  have hd : 0 < δ := lt_min hτ (by positivity)
  have hδ : F*δ ≤ 1/2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*(F+1))).mp (min_le_right τ (1/(2*(F+1))))
    change δ * _ ≤ _ at ht
    linarith
  have hY : 1 ≤ 2+X := by linarith
  have h₁ := rate_pos hc hb.lower_pos hY ν₀
  obtain ⟨ε,hε,R,K,A,L,Q,hw⟩ := w₀.parameters hY h₁ hd hν hp
    (show 0 < ε₀/4^κ by positivity) (CapMass.nearCost γ G) H C G c₀
  have hR : 2 ≤ R := by linarith [hw.geometry.enlarge,
    one_le_mul_of_one_le_of_one_le hY hw.geometry.band]
  obtain ⟨r₀,hr₀,hr⟩ := hw.small_scale hν hd (show δ ≤ τ from min_le_left _ _)
  obtain ⟨a,ha,h⟩ := uniform_threshold hk hu.le hR hw.geometry.wide w₀.index hw.positive hr₀ B
  refine ⟨a,ha,fun t ht r hr' hB' y hy => ?_⟩
  have hst : RadiusStep (u t) y w₀.n κ B ε Q R r₀ := by
    intro s hs'
    obtain ⟨hu',hq,ht'⟩ := hr s hs'
    exact step hl hb hg hν' hk he hc hs h₀ w₀.index hw hs'.1 hu' hq (by linarith)
      hF hB hp le_rfl hd hδ (ht'.trans ht)
  refine (h _ _ (hl.density _ (hτ.le.trans ht)) hst r hr' hB').trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr'.1.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hε)
    (Real.rpow_nonneg hr'.1.le _)

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
