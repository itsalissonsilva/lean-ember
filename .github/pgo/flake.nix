{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/ff8c1669a92f2e940794464130164ea73ed8c9a6";
  outputs = { self, nixpkgs }: let pkgs = import nixpkgs { system = "x86_64-linux"; }; in {
    devShell.x86_64-linux = pkgs.stdenv.mkDerivation {
      name = "arena";
      buildInputs = with pkgs; [ python3 rustc cargo rustc.llvmPackages.libllvm ];
    };
  };
}
