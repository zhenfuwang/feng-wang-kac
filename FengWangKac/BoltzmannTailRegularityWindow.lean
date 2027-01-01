import FengWangKac.BoltzmannTailRegularityCutoff

/-! # Uniform one-radius preparation from a single positive time slice -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

open LocalMass.Kato

theorem prepare (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) (hK : 1 ≤ K) (hm : κ < m) (k : ℕ) :
    ∃ P δ : ℝ, 1 ≤ P ∧ 0 < δ ∧ ∀ ε > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ T ≥ τ, Growth (u T) a K m →
        0 ≤ T-δ*a^ν₀ ∧ CapMass.Window u T κ ν₀ a P δ ε k := by
  let B := CapMass.budget K m κ
  have hB : 0 ≤ B := (budget_pos hK hm).le
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ ≤ 3 := by linarith [S.soft.1,hb.exponent.1]
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨H,h₀⟩ := Kato.tilt (k+3)
  let P := 2*(1 + 8 * 48^(k+3) * B)
  have hp : 1 ≤ P := by
    have hh : 0 ≤ 8*48^(k+3)*B := by positivity
    unfold P
    linarith
  let F := Kato.fee γ ν₀ G H P
  have hF : 0 ≤ F := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) (zero_le_one.trans hp) ν₀
  let δ := min τ (1/(2*(F+1)))
  have hd : 0 < δ := lt_min hτ (by positivity)
  have hδ : F*δ ≤ 1/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(F+1))).mp (min_le_right τ (1/(2*(F+1))))
    change δ * _ ≤ _ at he
    linarith
  refine ⟨P,δ,hp,hd,?_⟩
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,light hl (by linarith : 0 < κ) hm K k
      (by positivity : 0 < ε/(2*2^k))] with a ha hh
  intro T hT hh'
  have hl' := hh T (hτ.le.trans hT) hh'
  have hb' : Budget (u T) a κ B := by
    intro x
    have hd' := hl.density T (hτ.le.trans hT)
    exact ((hh'.ball hd' hK (by linarith) x).full_cut hd' (by linarith)
      (by linarith) hm ha.1 ha.2).le
  have ha' := ha.1
  have hs : 0 ≤ T-δ*a^ν₀ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hd.le
      (Real.rpow_le_one ha'.le ha.2 hb.exponent.1.le)).trans ((min_le_left _ _).trans hT))
  have hst : T-δ*a^ν₀ ≤ T := sub_le_self _ (by positivity)
  have hm : Kato.fee γ ν₀ G H P * (T-(T-δ*a^ν₀)) ≤ a^ν₀/2 := by
    rw [sub_sub_cancel,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg ha'.le ν₀)).trans_eq (by ring)
  have hw := Kato.backward hl hb hg hν hk hu he h₀ (by omega) hB le_rfl ha' hs hst hm hb'
  refine ⟨hs,?_⟩
  intro t ht
  have ht' := hs.trans ht.1
  have hκ : 0 < κ := by linarith
  refine ⟨(hw t ht).outer (hl.density t ht') hκ ha' le_rfl,?_⟩
  exact Light.transfer (hl.density _ ht') (hl.density _ (hτ.le.trans hT)) ha (show k ≤ k+3 by omega)
    (by omega) hl' (Kato.transfer hl hb hg hν hκ he h₀ (by omega) (zero_le_one.trans hp)
      ha' ht' ht.2 le_rfl
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) hF).trans hm)
      (fun z hz => hw z ⟨ht.1.trans hz.1,hz.2⟩))

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
