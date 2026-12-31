import FengWangKac.BoltzmannHSEcrWeight

/-! # Critical terminal traces give one-scale windows without a strict Morrey exponent -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
/-- A bounded critical inverse moment and small weighted mass, required
simultaneously at a single radius for each tolerance. The inverse moment is
truncated at exactly that radius. -/
def Trace (f : Velocity → ℝ) (κ : ℝ) (k : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ε > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1,
    Budget f a κ B ∧ Light f a κ ε k

theorem window (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hT : 0 < T) (h : Trace (u T) κ k) :
    ∃ P δ : ℝ, 1 ≤ P ∧ 0 < δ ∧ ∀ ε > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1,
      0 ≤ T-δ*a^ν₀ ∧ CapMass.Window u T κ ν₀ a P δ ε k := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨H,h₀⟩ := tilt (k+3)
  let P := 2*(1 + 8 * 48^(k+3) * B)
  have hp : 1 ≤ P := by
    have hh : 0 ≤ 8*48^(k+3)*B := by positivity
    unfold P
    linarith
  let F := fee γ ν₀ G H P
  have hF : 0 ≤ F := fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) (zero_le_one.trans hp) ν₀
  let δ := min T (1/(2*(F+1)))
  have hd : 0 < δ := lt_min hT (by positivity)
  have hδ : F*δ ≤ 1/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(F+1))).mp (min_le_right T (1/(2*(F+1))))
    change δ * _ ≤ _ at he
    linarith
  refine ⟨P,δ,hp,hd,?_⟩
  intro ε hε
  obtain ⟨a,ha,hb',hl'⟩ := h (ε/(2*2^k)) (by positivity)
  have ha' := ha.1
  have hs : 0 ≤ T-δ*a^ν₀ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hd.le
      (Real.rpow_le_one ha'.le ha.2 hb.exponent.1.le)).trans (min_le_left _ _))
  have hst : T-δ*a^ν₀ ≤ T := sub_le_self _ (by positivity)
  have hm : fee γ ν₀ G H P * (T-(T-δ*a^ν₀)) ≤ a^ν₀/2 := by
    rw [sub_sub_cancel,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg ha'.le ν₀)).trans_eq (by ring)
  have hw := backward hl hb hg hν hk hu he h₀ (by omega) hB le_rfl ha' hs hst hm hb'
  refine ⟨a,ha,hs,?_⟩
  intro t ht
  have ht' := hs.trans ht.1
  have hκ : 0 < κ := by linarith
  refine ⟨(hw t ht).outer (hl.density t ht') hκ ha' le_rfl,?_⟩
  exact Light.transfer (hl.density _ ht') (hl.density _ hT.le) ha (show k ≤ k+3 by omega)
    (by omega) hl' (transfer hl hb hg hν hκ he h₀ (by omega) (zero_le_one.trans hp)
      ha' ht' ht.2 le_rfl
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) hF).trans hm)
      (fun z hz => hw z ⟨ht.1.trans hz.1,hz.2⟩))

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
