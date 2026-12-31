import FengWangKac.BoltzmannHSEoPeak

/-! # A uniform maximum principle on arbitrary stopped intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}

def Drift (b : Angular) (γ p q G M : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ v, (∀ w, f w ≤ f v) → M ≤ f v →
    softQ b γ f v ≤ G*(1+Fisher.Center.diss b γ f)*(f v)^(1+p) - (f v)^(1+q)

/-- The constants depend on the initial density, a lower angular law,
an upper second angular moment, and the most singular kinetic power.
They are independent of time and of the stopping threshold. -/
theorem drift (H : Balance γ₀ ν₀ σ k)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (f : Velocity → ℝ) :
    ∃ G > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄
      ⦃u : ℝ → Velocity → ℝ⦄, Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → u 0 = f →
      ∀ t ∈ Icc 0 T, Drift b' γ p q G M (u t) := by
  let I := Fisher.information f
  let E := moment 2 f
  let K := max E I
  obtain ⟨G,hG,n,hn,ha⟩ := peak H hp hq hu hb hY K (Fisher.cubicCap f)
  obtain ⟨K',_,hk'⟩ := Uniform.fisher_increment H.soft n I E
  obtain ⟨M,hM,hm⟩ := ha (moment (2*(n+6)) f + K')
  refine ⟨G,hG,M,hM,?_⟩
  intro b' γ Λ T c C a A L u ho hγ he hg hd hs h₀ t ht
  subst f
  obtain ⟨_,_,_,_,hb'⟩ := ho.power
  have hf := hs.slice t ht
  have hk : Expected volume (Relaxation.weight 2 (u t)) K := by
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hs.initial (LongTime.moments hs hb'.folded hγ ht)).le.trans
        (le_max_left _ _)⟩
  have hi := Fisher.regular_antitone hs hb' hγ hg hd (left_mem_Icc.mpr hs.time) ht ht.1
  have hj := hk' hb' ⟨he,hγ.2⟩ hg hd hs le_rfl le_rfl t ht
  exact hm ho hγ he hf hk (Fisher.regular_cubic hs hb' hγ hg hd ht)
    (hi.trans (le_max_right _ _))
    ⟨weight_int hf hn,(Uniform.moment_le hf (show 0 < 2*(n+6) by omega) (by omega)).trans hj⟩


end FengWangKac.Boltzmann.Continuation.Partial
