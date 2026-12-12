import Foundation
import Virtualization

func fail(_ message: String) -> Never {
    FileHandle.standardError.write(Data((message + "\n").utf8))
    exit(1)
}

final class Guest: NSObject, VZVirtualMachineDelegate {
    func guestDidStop(_ virtualMachine: VZVirtualMachine) {
        exit(0)
    }

    func virtualMachine(_ virtualMachine: VZVirtualMachine, didStopWithError error: Error) {
        fail("Linux guest failed: \(error)")
    }
}

guard CommandLine.arguments.count == 3 else { fail("expected kernel and guest root paths") }
guard VZVirtualMachine.isSupported else { fail("hardware virtualization unavailable") }
let linux = VZLinuxBootLoader(kernelURL: URL(fileURLWithPath: CommandLine.arguments[1]))
linux.commandLine = "console=hvc0 root=pel rootfstype=virtiofs ro init=/init panic=5 loglevel=3"
let filesystem = VZVirtioFileSystemDeviceConfiguration(tag: "pel")
let directory = VZSharedDirectory(url: URL(fileURLWithPath: CommandLine.arguments[2]), readOnly: true)
filesystem.share = VZSingleDirectoryShare(directory: directory)
let console = VZVirtioConsoleDeviceSerialPortConfiguration()
console.attachment = VZFileHandleSerialPortAttachment(fileHandleForReading: nil, fileHandleForWriting: FileHandle.standardOutput)
let config = VZVirtualMachineConfiguration()
config.bootLoader = linux
config.directorySharingDevices = [filesystem]
if FileManager.default.fileExists(atPath: CommandLine.arguments[2] + "/rosetta") {
    guard #available(macOS 13.0, *), VZLinuxRosettaDirectoryShare.availability == .installed else {
        fail("Linux x86-64 execution requires installed Rosetta support")
    }
    let share = VZVirtioFileSystemDeviceConfiguration(tag: "rosetta")
    do {
        share.share = try VZLinuxRosettaDirectoryShare()
    } catch {
        fail("Linux Rosetta share failed \(error)")
    }
    config.directorySharingDevices.append(share)
}
let producing = FileManager.default.fileExists(atPath: CommandLine.arguments[2] + "/builds.json")
let checking = FileManager.default.fileExists(atPath: CommandLine.arguments[2] + "/pel-verify")
config.cpuCount = 2
config.memorySize = (producing ? 4096 : checking ? 2048 : 512) << 20
config.serialPorts = [console]
config.entropyDevices = [VZVirtioEntropyDeviceConfiguration()]
do {
    try config.validate()
} catch {
    fail("Linux guest configuration failed: \(error)")
}
let guest = Guest()
let machine = VZVirtualMachine(configuration: config)
machine.delegate = guest
machine.start { result in
    if case let .failure(error) = result { fail("Linux guest could not start: \(error)") }
}
dispatchMain()
